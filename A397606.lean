/-
  Formal Proof of the OEIS A397606 Conjecture in Lean 4
  =====================================================

  OEIS A397606 (https://oeis.org/A397606):
    a(n) = denominator(A069835(n) / 2^n)
         = denominator((1 / 2^n) * Sum_{k=0..n} C(n, k)^2 * 3^k)
         = denominator(P_n(2)), where P_n is the n-th Legendre polynomial.

  Conjecture (OEIS A397606, Jul 2026):
    a(2*n)   = 2 ^ A005187(n)
    a(2*n+1) = max(1, a(2*n) / 2)
    for all n >= 0, where A005187(n) = 2*n - s_2(n) and s_2(n) is the binary
    digit sum (popcount) of n.

  Proof outline:
    1. Formal power series identity in Z[[X]]:
         ((1 + X) * (3 + X))^n = ((2 + X)^2 - 1)^n.
       Extracting the coefficient of X^n on both sides yields:
         A069835(n) = Sum_{k=0..floor(n/2)} (-1)^k * C(n, k) * C(2n - 2k, n) * 2^(n - 2k).
    2. Exact 2-adic factorization of factorials (Legendre's formula):
         n! = 2^(n - s_2(n)) * o_n   with o_n odd.
       Combined with k! * (n-k)! * (n-2k)! * C(n,k) * C(2n-2k,n) = (2n-2k)!,
       the exact 2-adic valuation of T(n,k) = C(n,k) * C(2n-2k,n) * 2^(n-2k) is:
         E(n, k) = n - 2k + s_2(k) + s_2(n - 2k).
    3. By subadditivity of binary digit sum (s_2(a) + s_2(b) >= s_2(a + b)):
       - For n = 2m: E(2m, m) = s_2(m), while E(2m, k) >= s_2(m) + 2 for k < m.
         Hence 2^(s_2(m)) || A069835(2m), giving denominator 2^(2m - s_2(m)) = 2^A005187(m).
       - For n = 2m + 1: E(2m+1, m) = s_2(m) + 2, while E(2m+1, k) >= s_2(m) + 4 for k < m.
         Hence 2^(s_2(m)+2) || A069835(2m+1), giving denominator max(1, 2^A005187(m) / 2).

  Verified in pure Lean 4 (no Mathlib, zero `sorry`, standard axioms only).
-/

-- ============================================================
-- 1. Core Definitions
-- ============================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binary digit sum (popcount) s_2(n) = A000120(n). -/
def s2 : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + s2 ((n + 1) / 2)
termination_by n => n

/-- OEIS A005187(n) = 2*n - s_2(n) = v_2((2n)!). -/
def A005187 (n : Nat) : Nat := 2 * n - s2 n

/-- Sum over k = 0..m-1 of f k in Nat. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

/-- Sum over k = 0..m-1 of f k in Int. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumInt f m + f m

/-- OEIS A069835(n) = Sum_{k=0..n} C(n, k)^2 * 3^k. -/
def A069835 (n : Nat) : Nat :=
  sumNat (fun k => choose n k * choose n k * 3 ^ k) (n + 1)

/-- OEIS A397606(n) = denominator(A069835(n) / 2^n). -/
def A397606 (n : Nat) : Nat :=
  2 ^ n / Nat.gcd (A069835 n) (2 ^ n)

-- ============================================================
-- 2. Basic Properties of `sumInt`, `choose`, `fact`
-- ============================================================

theorem sumInt_congr {f g : Nat → Int} {m : Nat} (h : ∀ k < m, f k = g k) :
    sumInt f m = sumInt g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumInt_zero (m : Nat) : sumInt (fun _ => (0 : Int)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumInt, ih]

theorem sumInt_add (f g : Nat → Int) (m : Nat) :
    sumInt (fun k => f k + g k) m = sumInt f m + sumInt g m := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => simp [sumInt, ih]; omega

theorem sumInt_sub (f g : Nat → Int) (m : Nat) :
    sumInt (fun k => f k - g k) m = sumInt f m - sumInt g m := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => simp [sumInt, ih]; omega

theorem sumInt_mul_left (c : Int) (f : Nat → Int) (m : Nat) :
    sumInt (fun k => c * f k) m = c * sumInt f m := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => simp [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (f : Nat → Int) (c : Int) (m : Nat) :
    sumInt (fun k => f k * c) m = sumInt f m * c := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => simp [sumInt, ih, Int.add_mul]

theorem sumInt_swap (f : Nat → Nat → Int) (a b : Nat) :
    sumInt (fun i => sumInt (fun j => f i j) b) a =
    sumInt (fun j => sumInt (fun i => f i j) a) b := by
  induction a with
  | zero => simp [sumInt, sumInt_zero]
  | succ a ih =>
    simp only [sumInt]
    rw [ih, ← sumInt_add]

theorem sumInt_succ_left (f : Nat → Int) (m : Nat) :
    sumInt f (m + 1) = f 0 + sumInt (fun k => f (k + 1)) m := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih =>
    have hL : sumInt f (m + 1 + 1) = sumInt f (m + 1) + f (m + 1) := rfl
    have hR : sumInt (fun k => f (k + 1)) (m + 1) =
              sumInt (fun k => f (k + 1)) m + f (m + 1) := rfl
    rw [hL, hR, ih]
    omega

theorem sumInt_reverse (f : Nat → Int) (m : Nat) :
    sumInt (fun k => f (m - 1 - k)) m = sumInt f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumInt_succ_left]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, sumInt]
    have h1 : sumInt (fun k => f (m - (k + 1))) m = sumInt (fun k => f (m - 1 - k)) m := by
      apply sumInt_congr
      intro k hk
      have : m - (k + 1) = m - 1 - k := by omega
      rw [this]
    rw [h1, ih]
    omega

theorem sumInt_ofNat (f : Nat → Nat) (m : Nat) :
    (sumNat f m : Int) = sumInt (fun k => (f k : Int)) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumNat, sumInt, ih]

theorem sumInt_extend (f : Nat → Int) {m n : Nat} (hmn : m ≤ n)
    (hz : ∀ k, m ≤ k → k < n → f k = 0) :
    sumInt f n = sumInt f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · simp only [sumInt]
      rw [hz n (by omega) (by omega), Int.add_zero]
      exact ih (by omega) (fun k hk1 hk2 => hz k hk1 (by omega))

theorem sumInt_dvd (d : Int) (f : Nat → Int) (m : Nat) (h : ∀ k < m, d ∣ f k) :
    d ∣ sumInt f m := by
  induction m with
  | zero => exact Int.dvd_zero d
  | succ m ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun k hk => h k (by omega))) (h m (by omega))

theorem int_pow_ofNat (a k : Nat) : ((a : Int) ^ k) = ((a ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, Nat.pow_succ, Int.natCast_mul, ih]

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (show n < n + 1 by omega)]

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n →
    choose n k * fact k * fact (n - k) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hkn : k + 1 = n + 1
    · have hkn' : k = n := by omega
      subst hkn'
      simp [choose_self, fact]
    · have hk_le : k ≤ n := by omega
      have hk1_le : k + 1 ≤ n := by omega
      have ih1 := choose_mul_fact n k hk_le
      have ih2 := choose_mul_fact n (k + 1) hk1_le
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub2]; rfl
      rw [hsub]
      simp only [choose]
      calc (choose n k + choose n (k + 1)) * fact (k + 1) * fact (n - k)
          = choose n k * fact (k + 1) * fact (n - k) +
            choose n (k + 1) * fact (k + 1) * fact (n - k) := by
              rw [Nat.add_mul, Nat.add_mul]
        _ = choose n k * ((k + 1) * fact k) * fact (n - k) +
            choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
              congr 1
              rw [hfnk]
        _ = (k + 1) * (choose n k * fact k * fact (n - k)) +
            (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
              congr 1 <;> ac_rfl
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [ih1, ih2]
        _ = ((k + 1) + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by congr 1; omega
        _ = fact (n + 1) := rfl

theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hprod_pos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  have heq : choose n (n - k) * (fact k * fact (n - k)) =
             choose n k * (fact k * fact (n - k)) := by
    calc choose n (n - k) * (fact k * fact (n - k))
        = choose n (n - k) * fact (n - k) * fact k := by ac_rfl
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * (fact k * fact (n - k)) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hprod_pos heq

theorem choose_prod_fact (n k : Nat) (h : 2 * k ≤ n) :
    fact k * fact (n - k) * fact (n - 2 * k) * (choose n k * choose (2 * n - 2 * k) n) =
    fact (2 * n - 2 * k) := by
  have h1 := choose_mul_fact n k (by omega)
  have h2 := choose_mul_fact (2 * n - 2 * k) n (by omega)
  have hsub : 2 * n - 2 * k - n = n - 2 * k := by omega
  rw [hsub] at h2
  have hfn : 0 < fact n := fact_pos n
  have heq : fact n * (fact k * fact (n - k) * fact (n - 2 * k) *
      (choose n k * choose (2 * n - 2 * k) n)) = fact n * fact (2 * n - 2 * k) := by
    calc fact n * (fact k * fact (n - k) * fact (n - 2 * k) *
            (choose n k * choose (2 * n - 2 * k) n))
        = (choose n k * fact k * fact (n - k)) *
          (choose (2 * n - 2 * k) n * fact n * fact (n - 2 * k)) := by ac_rfl
      _ = fact n * fact (2 * n - 2 * k) := by rw [h1, h2]
  exact Nat.eq_of_mul_eq_mul_left hfn heq

-- ============================================================
-- 3. Formal Power Series over Int (Z[[X]])
-- ============================================================

abbrev FPS := Nat → Int

def fpsOne : FPS := fun k => if k = 0 then 1 else 0
def fpsSub (f g : FPS) : FPS := fun k => f k - g k
def fpsMul (f g : FPS) : FPS := fun k => sumInt (fun i => f i * g (k - i)) (k + 1)

def fpsPow (f : FPS) : Nat → FPS
  | 0 => fpsOne
  | n + 1 => fpsMul (fpsPow f n) f

/-- Linear polynomial `c + X`. -/
def fpsLin (c : Int) : FPS := fun k => if k = 0 then c else if k = 1 then 1 else 0

theorem fpsMul_comm (f g : FPS) : fpsMul f g = fpsMul g f := by
  funext k
  simp only [fpsMul]
  rw [← sumInt_reverse (fun i => f i * g (k - i)) (k + 1)]
  apply sumInt_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

theorem fpsMul_assoc (f g h : FPS) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext k
  simp only [fpsMul]
  have hL : sumInt (fun m => sumInt (fun i => f i * g (m - i)) (m + 1) * h (k - m)) (k + 1) =
            sumInt (fun m => sumInt (fun i =>
              if i ≤ m then f i * g (m - i) * h (k - m) else 0) (k + 1)) (k + 1) := by
    apply sumInt_congr
    intro m hm
    rw [← sumInt_mul_right]
    symm
    rw [sumInt_extend (fun i => if i ≤ m then f i * g (m - i) * h (k - m) else 0)
        (m := m + 1) (n := k + 1) (by omega)]
    · apply sumInt_congr
      intro i hi
      simp [show i ≤ m by omega]
    · intro i hi1 _
      simp [show ¬(i ≤ m) by omega]
  have hR : sumInt (fun i => f i * sumInt (fun j => g j * h (k - i - j)) (k - i + 1)) (k + 1) =
            sumInt (fun i => sumInt (fun m =>
              if i ≤ m then f i * g (m - i) * h (k - m) else 0) (k + 1)) (k + 1) := by
    apply sumInt_congr
    intro i hi
    rw [← sumInt_mul_left]
    have hshift : ∀ a : Nat, a ≤ k + 1 →
        sumInt (fun m => if i ≤ m then f i * g (m - i) * h (k - m) else 0) a =
        if i < a then sumInt (fun j => f i * (g j * h (k - i - j))) (a - i) else 0 := by
      intro a ha
      induction a with
      | zero => simp [sumInt]
      | succ a iha =>
        simp only [sumInt]
        rw [iha (by omega)]
        by_cases hia : i < a
        · have h1 : i < a + 1 := by omega
          have h2 : i ≤ a := by omega
          have h3 : a + 1 - i = (a - i) + 1 := by omega
          simp only [h1, h2, hia, ↓reduceIte, h3, sumInt]
          have h4 : k - i - (a - i) = k - a := by omega
          rw [h4, Int.mul_assoc]
        · by_cases heq : i = a
          · subst heq
            have h1 : i < i + 1 := by omega
            have h2 : i + 1 - i = 1 := by omega
            simp only [h1, Nat.le_refl, ↓reduceIte, hia, h2, sumInt, Nat.sub_self, Nat.sub_zero,
                       Int.zero_add, Int.mul_assoc]
          · have h1 : ¬(i < a + 1) := by omega
            have h2 : ¬(i ≤ a) := by omega
            simp [h1, h2, hia]
    rw [hshift (k + 1) (Nat.le_refl _)]
    have hi1 : i < k + 1 := hi
    have hsub : k + 1 - i = k - i + 1 := by omega
    simp [hi1, hsub]
  rw [hL, hR, sumInt_swap]

theorem fpsMul_one (f : FPS) : fpsMul f fpsOne = f := by
  funext k
  simp only [fpsMul, fpsOne]
  rw [sumInt]
  have hzero : sumInt (fun i => f i * (if k - i = 0 then (1 : Int) else 0)) k = 0 := by
    calc sumInt (fun i => f i * (if k - i = 0 then (1 : Int) else 0)) k
        = sumInt (fun _ => (0 : Int)) k := by
            apply sumInt_congr
            intro i hi
            have hne : k - i ≠ 0 := by omega
            simp only [hne, ↓reduceIte, Int.mul_zero]
      _ = 0 := sumInt_zero k
  rw [hzero, Int.zero_add]
  simp

theorem fpsOne_mul (f : FPS) : fpsMul fpsOne f = f := by
  rw [fpsMul_comm, fpsMul_one]

theorem fpsMul_sub (f g h : FPS) : fpsMul (fpsSub f g) h = fpsSub (fpsMul f h) (fpsMul g h) := by
  funext k
  simp only [fpsMul, fpsSub]
  rw [← sumInt_sub]
  apply sumInt_congr
  intro i _
  exact Int.sub_mul (f i) (g i) (h (k - i))

theorem fpsPow_mul (f g : FPS) (n : Nat) :
    fpsPow (fpsMul f g) n = fpsMul (fpsPow f n) (fpsPow g n) := by
  induction n with
  | zero => simp [fpsPow, fpsMul_one]
  | succ n ih =>
    simp only [fpsPow]
    rw [ih]
    calc fpsMul (fpsMul (fpsPow f n) (fpsPow g n)) (fpsMul f g)
        = fpsMul (fpsPow f n) (fpsMul (fpsPow g n) (fpsMul f g)) :=
            fpsMul_assoc _ _ _
      _ = fpsMul (fpsPow f n) (fpsMul (fpsMul (fpsPow g n) f) g) := by
            rw [← fpsMul_assoc (fpsPow g n) f g]
      _ = fpsMul (fpsPow f n) (fpsMul (fpsMul f (fpsPow g n)) g) := by
            rw [fpsMul_comm (fpsPow g n) f]
      _ = fpsMul (fpsPow f n) (fpsMul f (fpsMul (fpsPow g n) g)) := by
            rw [fpsMul_assoc f (fpsPow g n) g]
      _ = fpsMul (fpsMul (fpsPow f n) f) (fpsMul (fpsPow g n) g) :=
            (fpsMul_assoc _ _ _).symm

theorem fpsPow_add (f : FPS) (a b : Nat) :
    fpsPow f (a + b) = fpsMul (fpsPow f a) (fpsPow f b) := by
  induction b with
  | zero => simp [fpsPow, fpsMul_one]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [fpsPow]
    rw [ih, fpsMul_assoc]

theorem fpsPow_pow (f : FPS) (a b : Nat) :
    fpsPow (fpsPow f a) b = fpsPow f (a * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change fpsMul (fpsPow (fpsPow f a) b) (fpsPow f a) = fpsPow f (a * (b + 1))
    rw [ih, Nat.mul_succ, fpsPow_add]

/-- Binomial theorem for `(c + X)^n`. -/
theorem fpsPow_lin (c : Int) (n : Nat) :
    ∀ k, fpsPow (fpsLin c) n k = if k ≤ n then (choose n k : Int) * c ^ (n - k) else 0 := by
  induction n with
  | zero =>
    intro k
    simp only [fpsPow, fpsOne]
    cases k with
    | zero => simp [choose]
    | succ k => simp
  | succ n ih =>
    intro k
    simp only [fpsPow, fpsMul]
    cases k with
    | zero =>
      simp [sumInt, ih 0, fpsLin, choose, Int.pow_succ]
    | succ k =>
      simp only [sumInt]
      have hzero : sumInt (fun i => fpsPow (fpsLin c) n i * fpsLin c (k + 1 - i)) k = 0 := by
        rw [← sumInt_zero k]
        apply sumInt_congr
        intro i hi
        have h0 : k + 1 - i ≠ 0 := by omega
        have h1 : k + 1 - i ≠ 1 := by omega
        simp [fpsLin, h0, h1]
      rw [hzero, Int.zero_add]
      have hsub1 : k + 1 - k = 1 := by omega
      have hsub0 : k + 1 - (k + 1) = 0 := by omega
      rw [hsub1, hsub0]
      simp only [fpsLin, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Int.mul_one]
      rw [ih k, ih (k + 1)]
      by_cases hkn : k + 1 ≤ n + 1
      · simp only [hkn, ↓reduceIte]
        have hk_le : k ≤ n := by omega
        simp only [hk_le, ↓reduceIte]
        by_cases hk1_le : k + 1 ≤ n
        · simp only [hk1_le, ↓reduceIte, choose]
          have hpow : c ^ (n - k) = c ^ (n - (k + 1)) * c := by
            have hsub : n - k = (n - (k + 1)) + 1 := by omega
            rw [hsub, Int.pow_succ]
          have hsubn : n + 1 - (k + 1) = n - k := by omega
          rw [hsubn, hpow]
          have hcast : ((choose n k + choose n (k + 1) : Nat) : Int) =
                       (choose n k : Int) + (choose n (k + 1) : Int) := Int.natCast_add _ _
          rw [hcast, Int.add_mul, Int.mul_assoc]
        · have heq : k = n := by omega
          subst heq
          simp only [hk1_le, ↓reduceIte, Int.zero_mul, Int.add_zero, Nat.sub_self, choose_self]
      · have hk_gt : ¬(k ≤ n) := by omega
        have hk1_gt : ¬(k + 1 ≤ n) := by omega
        simp [hkn, hk_gt, hk1_gt]

/-- Binomial theorem for `(f - 1)^n`. -/
theorem fpsPow_sub_one (f : FPS) (n : Nat) :
    ∀ k, fpsPow (fpsSub f fpsOne) n k =
      sumInt (fun j => (-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n - j) k) (n + 1) := by
  induction n with
  | zero =>
    intro k
    simp [fpsPow, sumInt, choose]
  | succ n ih =>
    intro k
    have hstep : fpsPow (fpsSub f fpsOne) (n + 1) =
                 fpsSub (fpsMul (fpsPow (fpsSub f fpsOne) n) f) (fpsPow (fpsSub f fpsOne) n) := by
      simp only [fpsPow]
      rw [fpsMul_comm, fpsMul_sub, fpsMul_comm f, fpsOne_mul]
    rw [hstep]
    simp only [fpsSub]
    have hmul : fpsMul (fpsPow (fpsSub f fpsOne) n) f k =
        sumInt (fun j => (-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n + 1 - j) k) (n + 1) := by
      simp only [fpsMul]
      have h1 : sumInt (fun i => fpsPow (fpsSub f fpsOne) n i * f (k - i)) (k + 1) =
                sumInt (fun i => sumInt (fun j =>
                  (-1 : Int) ^ j * (choose n j : Int) * (fpsPow f (n - j) i * f (k - i))) (n + 1)) (k + 1) := by
        apply sumInt_congr
        intro i _
        rw [ih i, ← sumInt_mul_right]
        apply sumInt_congr
        intro j _
        rw [Int.mul_assoc]
      rw [h1, sumInt_swap]
      apply sumInt_congr
      intro j hj
      rw [sumInt_mul_left]
      congr 1
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      rfl
    rw [hmul, ih k]
    rw [sumInt_succ_left (m := n)]
    rw [sumInt_succ_left (m := n + 1)]
    have h0 : (-1 : Int) ^ 0 * (choose (n + 1) 0 : Int) * fpsPow f (n + 1 - 0) k =
              (-1 : Int) ^ 0 * (choose n 0 : Int) * fpsPow f (n + 1 - 0) k := by
      simp [choose]
    rw [h0]
    have hshift :
        sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose (n + 1) (j + 1) : Int) *
          fpsPow f (n + 1 - (j + 1)) k) (n + 1) =
        sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose n (j + 1) : Int) *
          fpsPow f (n - j) k) n -
        sumInt (fun j => (-1 : Int) ^ j * (choose n j : Int) *
          fpsPow f (n - j) k) (n + 1) := by
      have hunfL :
          sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose (n + 1) (j + 1) : Int) *
            fpsPow f (n + 1 - (j + 1)) k) (n + 1) =
          sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose (n + 1) (j + 1) : Int) *
            fpsPow f (n + 1 - (j + 1)) k) n +
          (-1 : Int) ^ (n + 1) * (choose (n + 1) (n + 1) : Int) *
            fpsPow f (n + 1 - (n + 1)) k := rfl
      have hunfR :
          sumInt (fun j => (-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n - j) k) (n + 1) =
          sumInt (fun j => (-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n - j) k) n +
          (-1 : Int) ^ n * (choose n n : Int) * fpsPow f (n - n) k := rfl
      rw [hunfL, hunfR]
      have hlast : (-1 : Int) ^ (n + 1) * (choose (n + 1) (n + 1) : Int) *
          fpsPow f (n + 1 - (n + 1)) k =
          - ((-1 : Int) ^ n * (choose n n : Int) * fpsPow f (n - n) k) := by
        simp only [choose_self, Nat.sub_self, Int.pow_succ, Int.mul_neg, Int.neg_mul]
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h1, Int.mul_one]
      rw [hlast]
      have hmid :
          sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose (n + 1) (j + 1) : Int) *
            fpsPow f (n + 1 - (j + 1)) k) n =
          sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose n (j + 1) : Int) * fpsPow f (n - j) k -
            (-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n - j) k) n := by
        apply sumInt_congr
        intro j _
        simp only [Nat.add_sub_add_right, choose]
        have hcast : ((choose n j + choose n (j + 1) : Nat) : Int) =
                     (choose n j : Int) + (choose n (j + 1) : Int) := Int.natCast_add _ _
        rw [hcast, Int.mul_add, Int.add_mul]
        have hpow : (-1 : Int) ^ (j + 1) = -((-1 : Int) ^ j) := by
          rw [Int.pow_succ]; omega
        rw [hpow]
        have hneg : -((-1 : Int) ^ j) * (choose n j : Int) * fpsPow f (n - j) k =
                    -((-1 : Int) ^ j * (choose n j : Int) * fpsPow f (n - j) k) := by
          rw [Int.neg_mul, Int.neg_mul]
        rw [hneg]
        omega
      rw [hmid, sumInt_sub]
      omega
    rw [hshift]
    have hsub_eq : sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose n (j + 1) : Int) *
        fpsPow f (n + 1 - (j + 1)) k) n =
      sumInt (fun j => (-1 : Int) ^ (j + 1) * (choose n (j + 1) : Int) *
        fpsPow f (n - j) k) n := by
      apply sumInt_congr
      intro j _; simp only [Nat.add_sub_add_right]
    rw [hsub_eq]
    omega

/-- Key polynomial identity: `(1 + X)(3 + X) = (2 + X)^2 - 1`. -/
theorem lin_one_mul_three_eq :
    fpsMul (fpsLin 1) (fpsLin 3) = fpsSub (fpsPow (fpsLin 2) 2) fpsOne := by
  funext k
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    simp only [fpsSub, fpsOne, show k + 3 ≠ 0 by omega, ↓reduceIte, Int.sub_zero]
    have hL : fpsMul (fpsLin 1) (fpsLin 3) (k + 3) = 0 := by
      simp only [fpsMul]
      rw [← sumInt_zero (k + 4)]
      apply sumInt_congr
      intro i _
      by_cases hi : i ≤ 1
      · have h0 : k + 3 - i ≠ 0 := by omega
        have h1 : k + 3 - i ≠ 1 := by omega
        simp [fpsLin, h0, h1]
      · have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        simp [fpsLin, h0, h1]
    have hR : fpsPow (fpsLin 2) 2 (k + 3) = 0 := by
      rw [fpsPow_lin]
      simp [show ¬(k + 3 ≤ 2) by omega]
    rw [hL, hR]

/-- Legendre polynomial identity at `x = 2`:
    `A069835(n) = Sum_{k=0..n/2} (-1)^k * C(n, k) * C(2n - 2k, n) * 2^(n - 2k)`. -/
theorem A069835_eq_legendre_sum (n : Nat) :
    (A069835 n : Int) =
      sumInt (fun k => (-1 : Int) ^ k *
        ((choose n k * choose (2 * n - 2 * k) n * 2 ^ (n - 2 * k) : Nat) : Int))
        (n / 2 + 1) := by
  have hpow : fpsPow (fpsMul (fpsLin 1) (fpsLin 3)) n n =
              fpsPow (fpsSub (fpsPow (fpsLin 2) 2) fpsOne) n n := by
    rw [lin_one_mul_three_eq]
  have hL : fpsPow (fpsMul (fpsLin 1) (fpsLin 3)) n n = (A069835 n : Int) := by
    rw [fpsPow_mul]
    simp only [fpsMul, A069835, sumInt_ofNat]
    apply sumInt_congr
    intro k hk
    rw [fpsPow_lin, fpsPow_lin]
    have h1 : k ≤ n := by omega
    have h2 : n - k ≤ n := by omega
    have h3 : n - (n - k) = k := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    rw [choose_symm n k h1]
    have hone : (1 : Int) ^ (n - k) = 1 := by
      have := int_pow_ofNat 1 (n - k)
      rw [Nat.one_pow] at this
      exact this
    have hpow3 : (3 : Int) ^ k = ((3 ^ k : Nat) : Int) := int_pow_ofNat 3 k
    rw [hone, Int.mul_one, hpow3]
    simp only [Int.natCast_mul, Int.mul_assoc]
  have hR : fpsPow (fpsSub (fpsPow (fpsLin 2) 2) fpsOne) n n =
      sumInt (fun k => (-1 : Int) ^ k *
        ((choose n k * choose (2 * n - 2 * k) n * 2 ^ (n - 2 * k) : Nat) : Int))
        (n / 2 + 1) := by
    rw [fpsPow_sub_one]
    rw [sumInt_extend
        (fun j => (-1 : Int) ^ j * (choose n j : Int) * fpsPow (fpsPow (fpsLin 2) 2) (n - j) n)
        (m := n / 2 + 1) (n := n + 1) (by omega)]
    · apply sumInt_congr
      intro k hk
      rw [fpsPow_pow, fpsPow_lin]
      have hmul2 : 2 * (n - k) = 2 * n - 2 * k := by omega
      have hle : n ≤ 2 * n - 2 * k := by omega
      have hsub : 2 * n - 2 * k - n = n - 2 * k := by omega
      rw [hmul2]
      simp only [hle, ↓reduceIte, hsub]
      have hpow2 : (2 : Int) ^ (n - 2 * k) = ((2 ^ (n - 2 * k) : Nat) : Int) :=
        int_pow_ofNat 2 (n - 2 * k)
      rw [hpow2]
      simp only [Int.natCast_mul, Int.mul_assoc]
    · intro k hk1 hk2
      rw [fpsPow_pow, fpsPow_lin]
      have hlt : ¬(n ≤ 2 * (n - k)) := by omega
      simp [hlt]
  rw [← hL, hpow, hR]

-- ============================================================
-- 4. Binary Digit Sum `s2` & Legendre's 2-adic Factorization
-- ============================================================

theorem s2_succ (n : Nat) : s2 (n + 1) = (n + 1) % 2 + s2 ((n + 1) / 2) := by
  rw [s2]

theorem s2_double (n : Nat) : s2 (2 * n) = s2 n := by
  cases n with
  | zero => rfl
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, s2_succ]
    have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, Nat.zero_add]

theorem s2_double_succ (n : Nat) : s2 (2 * n + 1) = s2 n + 1 := by
  rw [s2_succ]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  omega

theorem s2_le (n : Nat) : s2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [s2]
    | succ m =>
      rw [s2_succ]
      have hlt : (m + 1) / 2 < m + 1 := by omega
      have h1 := ih ((m + 1) / 2) hlt
      omega

theorem s2_mod_two (n : Nat) : s2 n = s2 (n / 2) + n % 2 := by
  cases n with
  | zero => simp [s2]
  | succ m =>
    rw [s2_succ]
    omega

theorem s2_subadd (a b : Nat) : s2 (a + b) ≤ s2 a + s2 b := by
  induction hsum : a + b using Nat.strongRecOn generalizing a b with
  | ind s ih =>
    by_cases ha : a = 0
    · subst ha
      have hs : s = b := by omega
      subst hs; simp [s2]
    · by_cases hb : b = 0
      · subst hb
        have hs : s = a := by omega
        subst hs; simp [s2]
      · have hsa : s2 a = s2 (a / 2) + a % 2 := s2_mod_two a
        have hsb : s2 b = s2 (b / 2) + b % 2 := s2_mod_two b
        have hsab : s2 s = s2 (s / 2) + s % 2 := s2_mod_two s
        rw [hsa, hsb, hsab]
        by_cases hc : a % 2 + b % 2 < 2
        · have hdiv : s / 2 = a / 2 + b / 2 := by omega
          have hmod : s % 2 = a % 2 + b % 2 := by omega
          rw [hdiv, hmod]
          have hlt : a / 2 + b / 2 < s := by omega
          have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
          omega
        · have hdiv : s / 2 = a / 2 + b / 2 + 1 := by omega
          have hmod : s % 2 = 0 := by omega
          rw [hdiv, hmod]
          have hlt1 : a / 2 + b / 2 + 1 < s := by omega
          have hih1 := ih (a / 2 + b / 2 + 1) hlt1 (a / 2 + b / 2) 1 rfl
          have hlt2 : a / 2 + b / 2 < s := by omega
          have hih2 := ih (a / 2 + b / 2) hlt2 (a / 2) (b / 2) rfl
          have hs1 : s2 1 = 1 := by rw [s2_succ]; simp [s2]
          omega

/-- Writing any positive integer `m + 1` as `2^a * b` with `b` odd and `s2(m + 1) + a = s2(m) + 1`. -/
theorem succ_two_decomp : ∀ m : Nat,
    ∃ a b : Nat, b % 2 = 1 ∧ m + 1 = 2 ^ a * b ∧ s2 (m + 1) + a = s2 m + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpar : m % 2 = 0
    · refine ⟨0, m + 1, by omega, by simp, ?_⟩
      have hm1 : s2 (m + 1) = s2 ((m + 1) / 2) + (m + 1) % 2 := s2_mod_two (m + 1)
      have hm0 : s2 m = s2 (m / 2) + m % 2 := s2_mod_two m
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      rw [hm1, hm0, hdiv]
      omega
    · have hlt : m / 2 < m := by omega
      rcases ih (m / 2) hlt with ⟨a, b, hodd, heq, hs⟩
      refine ⟨a + 1, b, hodd, ?_, ?_⟩
      · have hm1 : m + 1 = 2 * (m / 2 + 1) := by omega
        rw [hm1, heq, Nat.pow_succ]
        ac_rfl
      · have hm1 : m + 1 = 2 * (m / 2 + 1) := by omega
        have hm0 : s2 m = s2 (m / 2) + m % 2 := s2_mod_two m
        rw [hm1, s2_double, hm0]
        omega

/-- Legendre's exact 2-adic factorization: `n! = 2^(n - s2 n) * o` with `o` odd. -/
theorem fact_two_decomp (n : Nat) :
    ∃ o : Nat, o % 2 = 1 ∧ fact n = 2 ^ (n - s2 n) * o := by
  induction n with
  | zero => exact ⟨1, by decide, by simp [fact, s2]⟩
  | succ m ih =>
    rcases ih with ⟨o, hodd_o, hfact⟩
    rcases succ_two_decomp m with ⟨a, b, hodd_b, hm1, hs⟩
    refine ⟨b * o, ?_, ?_⟩
    · have : (b * o) % 2 = (b % 2 * (o % 2)) % 2 := Nat.mul_mod b o 2
      rw [this, hodd_b, hodd_o]
    · have hstep : fact (m + 1) = (2 ^ a * b) * (2 ^ (m - s2 m) * o) := by
        simp only [fact]
        rw [hm1, hfact]
      have hle_m : s2 m ≤ m := s2_le m
      have hle_m1 : s2 (m + 1) ≤ m + 1 := s2_le (m + 1)
      have hexp : a + (m - s2 m) = (m + 1) - s2 (m + 1) := by omega
      calc fact (m + 1)
          = (2 ^ a * b) * (2 ^ (m - s2 m) * o) := hstep
        _ = (2 ^ a * 2 ^ (m - s2 m)) * (b * o) := by ac_rfl
        _ = 2 ^ (a + (m - s2 m)) * (b * o) := by rw [← Nat.pow_add]
        _ = 2 ^ ((m + 1) - s2 (m + 1)) * (b * o) := by rw [hexp]

-- ============================================================
-- 5. Exact 2-adic Valuation of Legendre Terms and `A069835(n)`
-- ============================================================

theorem odd_coprime_two_pow (o e : Nat) (ho : o % 2 = 1) : Nat.gcd o (2 ^ e) = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ]
    have h2 : Nat.gcd o 2 = 1 := by
      have : Nat.gcd o 2 = Nat.gcd (o % 2) 2 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [this, ho]
      decide
    exact Nat.Coprime.mul_right ih h2

theorem pow_two_dvd_of_odd_mul {o t e o' : Nat} (ho : o % 2 = 1) (ho' : o' % 2 = 1)
    (heq : o * t = 2 ^ e * o') :
    2 ^ e ∣ t ∧ ¬(2 ^ (e + 1) ∣ t) := by
  constructor
  · have hdvd : 2 ^ e ∣ o * t := ⟨o', heq⟩
    have hcop : Nat.Coprime (2 ^ e) o := by
      rw [Nat.Coprime, Nat.gcd_comm]
      exact odd_coprime_two_pow o e ho
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro ⟨q, hq⟩
    rw [hq] at heq
    have h1 : 2 ^ e * (2 * (o * q)) = 2 ^ e * o' := by
      calc 2 ^ e * (2 * (o * q))
          = o * (2 ^ (e + 1) * q) := by rw [Nat.pow_succ]; ac_rfl
        _ = 2 ^ e * o' := heq
    have hpos : 0 < 2 ^ e := Nat.pow_pos (by decide)
    have h2 : 2 * (o * q) = o' := Nat.eq_of_mul_eq_mul_left hpos h1
    omega

/-- Exact 2-adic valuation of `T(n, k) = C(n, k) * C(2n - 2k, n) * 2^(n - 2k)` is
    `E(n, k) = n - 2k + s2(k) + s2(n - 2k)`. -/
theorem term_exact_two_pow (n k : Nat) (hk : 2 * k ≤ n) :
    let T := choose n k * choose (2 * n - 2 * k) n * 2 ^ (n - 2 * k)
    let E := (n - 2 * k) + s2 k + s2 (n - 2 * k)
    2 ^ E ∣ T ∧ ¬(2 ^ (E + 1) ∣ T) := by
  intro T E
  rcases fact_two_decomp k with ⟨o1, ho1, hf1⟩
  rcases fact_two_decomp (n - k) with ⟨o2, ho2, hf2⟩
  rcases fact_two_decomp (n - 2 * k) with ⟨o3, ho3, hf3⟩
  rcases fact_two_decomp (2 * n - 2 * k) with ⟨o4, ho4, hf4⟩
  have hprod := choose_prod_fact n k hk
  have hmul : fact k * fact (n - k) * fact (n - 2 * k) * T =
              fact (2 * n - 2 * k) * 2 ^ (n - 2 * k) := by
    calc fact k * fact (n - k) * fact (n - 2 * k) * T
        = (fact k * fact (n - k) * fact (n - 2 * k) *
            (choose n k * choose (2 * n - 2 * k) n)) * 2 ^ (n - 2 * k) := by
              dsimp [T]; ac_rfl
      _ = fact (2 * n - 2 * k) * 2 ^ (n - 2 * k) := by rw [hprod]
  rw [hf1, hf2, hf3, hf4] at hmul
  have hs2_2 : s2 (2 * n - 2 * k) = s2 (n - k) := by
    have : 2 * n - 2 * k = 2 * (n - k) := by omega
    rw [this, s2_double]
  have hle1 : s2 k ≤ k := s2_le k
  have hle2 : s2 (n - k) ≤ n - k := s2_le (n - k)
  have hle3 : s2 (n - 2 * k) ≤ n - 2 * k := s2_le (n - 2 * k)
  have hle4 : s2 (2 * n - 2 * k) ≤ 2 * n - 2 * k := s2_le (2 * n - 2 * k)
  let eL := (k - s2 k) + ((n - k) - s2 (n - k)) + ((n - 2 * k) - s2 (n - 2 * k))
  have hexp : (2 * n - 2 * k - s2 (2 * n - 2 * k)) + (n - 2 * k) = eL + E := by
    dsimp [eL, E]
    rw [hs2_2]
    omega
  have hclean : 2 ^ eL * ((o1 * o2 * o3) * T) = 2 ^ eL * (2 ^ E * o4) := by
    calc 2 ^ eL * ((o1 * o2 * o3) * T)
        = (2 ^ (k - s2 k) * o1) * (2 ^ (n - k - s2 (n - k)) * o2) *
          (2 ^ (n - 2 * k - s2 (n - 2 * k)) * o3) * T := by
            dsimp [eL]; rw [Nat.pow_add, Nat.pow_add]; ac_rfl
      _ = (2 ^ (2 * n - 2 * k - s2 (2 * n - 2 * k)) * o4) * 2 ^ (n - 2 * k) := hmul
      _ = (2 ^ (2 * n - 2 * k - s2 (2 * n - 2 * k)) * 2 ^ (n - 2 * k)) * o4 := by ac_rfl
      _ = 2 ^ ((2 * n - 2 * k - s2 (2 * n - 2 * k)) + (n - 2 * k)) * o4 := by rw [← Nat.pow_add]
      _ = 2 ^ (eL + E) * o4 := by rw [hexp]
      _ = 2 ^ eL * (2 ^ E * o4) := by rw [Nat.pow_add]; ac_rfl
  have hpos : 0 < 2 ^ eL := Nat.pow_pos (by decide)
  have hcancel : (o1 * o2 * o3) * T = 2 ^ E * o4 := Nat.eq_of_mul_eq_mul_left hpos hclean
  have ho123 : (o1 * o2 * o3) % 2 = 1 := by
    have h12 : (o1 * o2) % 2 = 1 := by
      rw [Nat.mul_mod, ho1, ho2]
    rw [Nat.mul_mod, h12, ho3]
  exact pow_two_dvd_of_odd_mul ho123 ho4 hcancel

theorem two_pow_dvd_of_le {a b x : Nat} (hab : a ≤ b) (h : 2 ^ b ∣ x) : 2 ^ a ∣ x := by
  have hd : 2 ^ a ∣ 2 ^ b := by
    refine ⟨2 ^ (b - a), ?_⟩
    rw [← Nat.pow_add]
    congr 1; omega
  exact Nat.dvd_trans hd h

theorem int_ofNat_dvd_iff (d x : Nat) : ((d : Int) ∣ (x : Int)) ↔ d ∣ x := by
  constructor
  · intro ⟨q, hq⟩
    by_cases hd : d = 0
    · subst hd
      have hx : x = 0 := by omega
      subst hx; exact ⟨0, rfl⟩
    · have hq_nonneg : 0 ≤ q := by
        cases hsign : q with
        | ofNat m => exact Int.natCast_nonneg m
        | negSucc k =>
          rw [hsign] at hq
          have hneg : (d : Int) * Int.negSucc k < 0 :=
            Int.mul_neg_of_pos_of_neg (by omega) (Int.negSucc_lt_zero k)
          omega
      refine ⟨q.toNat, ?_⟩
      have hq_eq : (q.toNat : Int) = q := Int.toNat_of_nonneg hq_nonneg
      rw [← hq_eq] at hq
      exact Int.ofNat.inj (by change (x : Int) = ((d * q.toNat : Nat) : Int); rw [Int.natCast_mul]; exact hq)
  · intro ⟨q, hq⟩
    exact ⟨(q : Int), by rw [hq, Int.natCast_mul]⟩

theorem neg_one_pow_sq : ∀ m : Nat, (-1 : Int) ^ m * (-1 : Int) ^ m = 1
  | 0 => rfl
  | m + 1 => by
    rw [Int.pow_succ]
    have h : (-1 : Int) ^ m * (-1) * ((-1) ^ m * (-1)) =
             ((-1 : Int) ^ m * (-1 : Int) ^ m) * ((-1) * (-1)) := by ac_rfl
    rw [h, neg_one_pow_sq m]
    rfl

theorem exact_two_pow_A069835_even (m : Nat) :
    2 ^ s2 m ∣ A069835 (2 * m) ∧ ¬(2 ^ (s2 m + 1) ∣ A069835 (2 * m)) := by
  have hsum := A069835_eq_legendre_sum (2 * m)
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv] at hsum
  simp only [sumInt] at hsum
  let pref := sumInt (fun k => (-1 : Int) ^ k *
    ((choose (2 * m) k * choose (2 * (2 * m) - 2 * k) (2 * m) * 2 ^ (2 * m - 2 * k) : Nat) : Int)) m
  let lastN := choose (2 * m) m * choose (2 * (2 * m) - 2 * m) (2 * m) * 2 ^ (2 * m - 2 * m)
  have hpref_dvd : ((2 ^ (s2 m + 1) : Nat) : Int) ∣ pref := by
    apply sumInt_dvd
    intro k hk
    have hterm := (term_exact_two_pow (2 * m) k (by omega)).1
    have hE : s2 m + 1 ≤ (2 * m - 2 * k) + s2 k + s2 (2 * m - 2 * k) := by
      have hsub : 2 * m - 2 * k = 2 * (m - k) := by omega
      rw [hsub, s2_double]
      have hsa := s2_subadd k (m - k)
      have hkm : k + (m - k) = m := by omega
      rw [hkm] at hsa
      omega
    have hd : 2 ^ (s2 m + 1) ∣
        choose (2 * m) k * choose (2 * (2 * m) - 2 * k) (2 * m) * 2 ^ (2 * m - 2 * k) :=
      two_pow_dvd_of_le hE hterm
    have hdi : ((2 ^ (s2 m + 1) : Nat) : Int) ∣
        ((choose (2 * m) k * choose (2 * (2 * m) - 2 * k) (2 * m) * 2 ^ (2 * m - 2 * k) : Nat) : Int) :=
      (int_ofNat_dvd_iff _ _).mpr hd
    exact Int.dvd_mul_of_dvd_right hdi
  have hlast := term_exact_two_pow (2 * m) m (by omega)
  have hE_last : (2 * m - 2 * m) + s2 m + s2 (2 * m - 2 * m) = s2 m := by
    simp [s2]
  rw [hE_last] at hlast
  constructor
  · rw [← int_ofNat_dvd_iff, hsum]
    have hpref_dvd' : ((2 ^ s2 m : Nat) : Int) ∣ pref := by
      have h2 : ((2 ^ s2 m : Nat) : Int) ∣ ((2 ^ (s2 m + 1) : Nat) : Int) := by
        rw [int_ofNat_dvd_iff, Nat.pow_succ]; exact ⟨2, rfl⟩
      exact Int.dvd_trans h2 hpref_dvd
    have hlast_dvd : ((2 ^ s2 m : Nat) : Int) ∣ ((-1 : Int) ^ m * (lastN : Int)) :=
      Int.dvd_mul_of_dvd_right ((int_ofNat_dvd_iff _ _).mpr hlast.1)
    exact Int.dvd_add hpref_dvd' hlast_dvd
  · intro hd
    have hdi : ((2 ^ (s2 m + 1) : Nat) : Int) ∣ (A069835 (2 * m) : Int) :=
      (int_ofNat_dvd_iff _ _).mpr hd
    rw [hsum] at hdi
    have hlast_signed : ((2 ^ (s2 m + 1) : Nat) : Int) ∣ ((-1 : Int) ^ m * (lastN : Int)) := by
      have hdiff := Int.dvd_sub hdi hpref_dvd
      have : pref + (-1 : Int) ^ m * (lastN : Int) - pref = (-1 : Int) ^ m * (lastN : Int) := by omega
      rw [this] at hdiff
      exact hdiff
    have hlast_dvd : ((2 ^ (s2 m + 1) : Nat) : Int) ∣ (lastN : Int) := by
      have h1 : ((2 ^ (s2 m + 1) : Nat) : Int) ∣ (-1 : Int) ^ m * ((-1 : Int) ^ m * (lastN : Int)) :=
        Int.dvd_mul_of_dvd_right hlast_signed
      have hsq : (-1 : Int) ^ m * ((-1 : Int) ^ m * (lastN : Int)) = (lastN : Int) := by
        rw [← Int.mul_assoc]
        have hpm : (-1 : Int) ^ m * (-1 : Int) ^ m = 1 := neg_one_pow_sq m
        rw [hpm, Int.one_mul]
      rw [hsq] at h1
      exact h1
    exact hlast.2 ((int_ofNat_dvd_iff _ _).mp hlast_dvd)

theorem exact_two_pow_A069835_odd (m : Nat) :
    2 ^ (s2 m + 2) ∣ A069835 (2 * m + 1) ∧ ¬(2 ^ (s2 m + 3) ∣ A069835 (2 * m + 1)) := by
  have hsum := A069835_eq_legendre_sum (2 * m + 1)
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at hsum
  simp only [sumInt] at hsum
  let pref := sumInt (fun k => (-1 : Int) ^ k *
    ((choose (2 * m + 1) k * choose (2 * (2 * m + 1) - 2 * k) (2 * m + 1) *
      2 ^ (2 * m + 1 - 2 * k) : Nat) : Int)) m
  let lastN := choose (2 * m + 1) m * choose (2 * (2 * m + 1) - 2 * m) (2 * m + 1) *
    2 ^ (2 * m + 1 - 2 * m)
  have hpref_dvd : ((2 ^ (s2 m + 3) : Nat) : Int) ∣ pref := by
    apply sumInt_dvd
    intro k hk
    have hterm := (term_exact_two_pow (2 * m + 1) k (by omega)).1
    have hE : s2 m + 3 ≤ (2 * m + 1 - 2 * k) + s2 k + s2 (2 * m + 1 - 2 * k) := by
      have hsub : 2 * m + 1 - 2 * k = 2 * (m - k) + 1 := by omega
      rw [hsub, s2_double_succ]
      have hsa := s2_subadd k (m - k)
      have hkm : k + (m - k) = m := by omega
      rw [hkm] at hsa
      omega
    have hd : 2 ^ (s2 m + 3) ∣
        choose (2 * m + 1) k * choose (2 * (2 * m + 1) - 2 * k) (2 * m + 1) *
        2 ^ (2 * m + 1 - 2 * k) :=
      two_pow_dvd_of_le hE hterm
    have hdi : ((2 ^ (s2 m + 3) : Nat) : Int) ∣
        ((choose (2 * m + 1) k * choose (2 * (2 * m + 1) - 2 * k) (2 * m + 1) *
          2 ^ (2 * m + 1 - 2 * k) : Nat) : Int) :=
      (int_ofNat_dvd_iff _ _).mpr hd
    exact Int.dvd_mul_of_dvd_right hdi
  have hlast := term_exact_two_pow (2 * m + 1) m (by omega)
  have hE_last : (2 * m + 1 - 2 * m) + s2 m + s2 (2 * m + 1 - 2 * m) = s2 m + 2 := by
    have hsub : 2 * m + 1 - 2 * m = 1 := by omega
    rw [hsub]
    have hs1 : s2 1 = 1 := by rw [s2_succ]; simp [s2]
    omega
  rw [hE_last] at hlast
  constructor
  · rw [← int_ofNat_dvd_iff, hsum]
    have hpref_dvd' : ((2 ^ (s2 m + 2) : Nat) : Int) ∣ pref := by
      have h2 : ((2 ^ (s2 m + 2) : Nat) : Int) ∣ ((2 ^ (s2 m + 3) : Nat) : Int) := by
        rw [int_ofNat_dvd_iff, Nat.pow_succ]; exact ⟨2, rfl⟩
      exact Int.dvd_trans h2 hpref_dvd
    have hlast_dvd : ((2 ^ (s2 m + 2) : Nat) : Int) ∣ ((-1 : Int) ^ m * (lastN : Int)) :=
      Int.dvd_mul_of_dvd_right ((int_ofNat_dvd_iff _ _).mpr hlast.1)
    exact Int.dvd_add hpref_dvd' hlast_dvd
  · intro hd
    have hdi : ((2 ^ (s2 m + 3) : Nat) : Int) ∣ (A069835 (2 * m + 1) : Int) :=
      (int_ofNat_dvd_iff _ _).mpr hd
    rw [hsum] at hdi
    have hlast_signed : ((2 ^ (s2 m + 3) : Nat) : Int) ∣ ((-1 : Int) ^ m * (lastN : Int)) := by
      have hdiff := Int.dvd_sub hdi hpref_dvd
      have : pref + (-1 : Int) ^ m * (lastN : Int) - pref = (-1 : Int) ^ m * (lastN : Int) := by omega
      rw [this] at hdiff
      exact hdiff
    have hlast_dvd : ((2 ^ (s2 m + 3) : Nat) : Int) ∣ (lastN : Int) := by
      have h1 : ((2 ^ (s2 m + 3) : Nat) : Int) ∣ (-1 : Int) ^ m * ((-1 : Int) ^ m * (lastN : Int)) :=
        Int.dvd_mul_of_dvd_right hlast_signed
      have hsq : (-1 : Int) ^ m * ((-1 : Int) ^ m * (lastN : Int)) = (lastN : Int) := by
        rw [← Int.mul_assoc]
        have hpm : (-1 : Int) ^ m * (-1 : Int) ^ m = 1 := neg_one_pow_sq m
        rw [hpm, Int.one_mul]
      rw [hsq] at h1
      exact h1
    exact hlast.2 ((int_ofNat_dvd_iff _ _).mp hlast_dvd)

-- ============================================================
-- 6. Main Theorems: OEIS A397606 Conjecture
-- ============================================================

theorem gcd_with_two_pow {x e n : Nat} (hle : e ≤ n)
    (hdvd : 2 ^ e ∣ x) (hndvd : ¬(2 ^ (e + 1) ∣ x)) :
    Nat.gcd x (2 ^ n) = 2 ^ e := by
  rcases hdvd with ⟨q, rfl⟩
  have hodd : q % 2 = 1 := by
    cases Nat.mod_two_eq_zero_or_one q with
    | inl h0 =>
      exfalso
      apply hndvd
      refine ⟨q / 2, ?_⟩
      have hq : q = 2 * (q / 2) := by omega
      rw [Nat.pow_succ]
      calc 2 ^ e * q = 2 ^ e * (2 * (q / 2)) := by rw [← hq]
        _ = 2 ^ e * 2 * (q / 2) := by ac_rfl
    | inr h1 => exact h1
  have hsplit : 2 ^ n = 2 ^ e * 2 ^ (n - e) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hsplit, Nat.gcd_mul_left, odd_coprime_two_pow q (n - e) hodd, Nat.mul_one]

/-- **Theorem 1 (OEIS A397606 Conjecture, Even Case)**:
    For every `n : Nat`, `A397606 (2 * n) = 2 ^ A005187 n`. -/
theorem oeis_A397606_even (n : Nat) :
    A397606 (2 * n) = 2 ^ A005187 n := by
  unfold A397606 A005187
  have hval := exact_two_pow_A069835_even n
  have hle : s2 n ≤ 2 * n := by
    have := s2_le n; omega
  rw [gcd_with_two_pow hle hval.1 hval.2]
  have hsplit : 2 ^ (2 * n) = 2 ^ s2 n * 2 ^ (2 * n - s2 n) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))

/-- **Theorem 2 (OEIS A397606 Conjecture, Odd Case)**:
    For every `n : Nat`, `A397606 (2 * n + 1) = max 1 (A397606 (2 * n) / 2)`. -/
theorem oeis_A397606_odd (n : Nat) :
    A397606 (2 * n + 1) = max 1 (A397606 (2 * n) / 2) := by
  rw [oeis_A397606_even n]
  cases n with
  | zero =>
    simp [A397606, A069835, A005187, s2, sumNat, choose]
  | succ m =>
    unfold A397606 A005187
    have hval := exact_two_pow_A069835_odd (m + 1)
    have hsle : s2 (m + 1) ≤ m + 1 := s2_le (m + 1)
    have hle : s2 (m + 1) + 2 ≤ 2 * (m + 1) + 1 := by omega
    rw [gcd_with_two_pow hle hval.1 hval.2]
    have hsplit : 2 ^ (2 * (m + 1) + 1) =
        2 ^ (s2 (m + 1) + 2) * 2 ^ (2 * (m + 1) + 1 - (s2 (m + 1) + 2)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have hexp_pos : 1 ≤ 2 * (m + 1) - s2 (m + 1) := by omega
    have hsub : 2 * (m + 1) + 1 - (s2 (m + 1) + 2) = 2 * (m + 1) - s2 (m + 1) - 1 := by omega
    rw [hsub]
    have hdiv2 : 2 ^ (2 * (m + 1) - s2 (m + 1)) / 2 = 2 ^ (2 * (m + 1) - s2 (m + 1) - 1) := by
      have h1 : 2 ^ (2 * (m + 1) - s2 (m + 1)) = 2 ^ (2 * (m + 1) - s2 (m + 1) - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [h1, Nat.mul_div_cancel _ (by decide)]
    rw [hdiv2]
    have hge1 : 1 ≤ 2 ^ (2 * (m + 1) - s2 (m + 1) - 1) := Nat.pow_pos (by decide)
    omega

#print axioms oeis_A397606_even
#print axioms oeis_A397606_odd
