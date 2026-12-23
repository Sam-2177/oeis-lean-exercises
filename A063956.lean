-- Proof of Velin Yanev's 2019 Conjecture on OEIS A063956
-- Statement (OEIS A063956, Feb 17 2019):
--   Let a(n) = A063956(n) be the sum of the unitary prime divisors of n
--   (primes p such that p ∣ n and p^2 ∤ n). Then for all n, m > 0:
--     a(n * m) = a(n) + a(m) - a(gcd(n^2, m)) - a(gcd(n, m^2)).
-- Verified in Lean 4.37.1 (core Lean, zero sorry, standard axioms only).

/-- Primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Computable primality test (for direct OEIS table sanity checks). -/
def isPrimeB (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all (fun d => d < 2 || p % d != 0)

/-- Sum of `f k` for `k = 0, 1, ..., limit - 1`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBelow f k + f k

/-- Contribution of a single integer `p` to A063956(n): `p` if `p` is a unitary prime divisor of `n`, else `0`. -/
noncomputable def unitaryTerm (p n : Nat) : Nat :=
  letI := Classical.propDecidable
  if IsPrime p ∧ p ∣ n ∧ ¬ (p * p ∣ n) then p else 0

/-- OEIS A063956(n): sum of the unitary prime divisors of `n`. -/
noncomputable def A063956 (n : Nat) : Nat :=
  sumBelow (fun p => unitaryTerm p n) (n + 1)

/-- Computable version for direct OEIS table verification. -/
def A063956_comp (n : Nat) : Nat :=
  sumBelow (fun p => if isPrimeB p && (n % p == 0) && (n % (p * p) != 0) then p else 0) (n + 1)

theorem check_A063956_values :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 18, 30].map A063956_comp =
    [0, 2, 3, 0, 5, 5, 7, 0, 0, 7, 3, 2, 10] := by decide

-- ============================================================
-- Euclid's Lemma & Prime-Square Divisibility (from scratch)
-- ============================================================

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hdvd with h1 | hp_eq
  · exact h1
  · exfalso; apply hnd; rw [← hp_eq]; exact Nat.gcd_dvd_right p a

theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (hab : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := coprime_of_prime_not_dvd hp ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hab

theorem prime_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b :=
  ⟨euclid_lemma hp, fun h => h.elim (fun ha => Nat.dvd_trans ha (Nat.dvd_mul_right a b))
                                    (fun hb => Nat.dvd_trans hb (Nat.dvd_mul_left b a))⟩

theorem prime_sq_dvd_mul_iff {p a b : Nat} (hp : IsPrime p) :
    p * p ∣ a * b ↔ p * p ∣ a ∨ p * p ∣ b ∨ (p ∣ a ∧ p ∣ b) := by
  constructor
  · intro h
    have hpos : p > 0 := by have := hp.1; omega
    have hpab : p ∣ a * b := Nat.dvd_trans (Nat.dvd_mul_right p p) h
    rcases euclid_lemma hp hpab with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : p ∣ k * b := by
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : p * (k * b) = p * (p * q) := by
          rw [← Nat.mul_assoc, hq, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hpos this
      rcases euclid_lemma hp h2 with ⟨r, rfl⟩ | hb
      · left; exact ⟨r, by rw [Nat.mul_assoc]⟩
      · right; right; exact ⟨Nat.dvd_mul_right p k, hb⟩
    · have h2 : p ∣ a * k := by
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have : p * (a * k) = p * (p * q) := by
          have h1 : a * (p * k) = p * (a * k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_assoc]
          rw [← h1, hq, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hpos this
      rcases euclid_lemma hp h2 with ha | ⟨r, rfl⟩
      · right; right; exact ⟨ha, Nat.dvd_mul_right p k⟩
      · right; left; exact ⟨r, by rw [Nat.mul_assoc]⟩
  · intro h
    rcases h with ha | hb | ⟨ha, hb⟩
    · exact Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    · exact Nat.dvd_trans hb (Nat.dvd_mul_left b a)
    · exact Nat.mul_dvd_mul ha hb

theorem prime_sq_dvd_sq_iff {p a : Nat} (hp : IsPrime p) :
    p * p ∣ a * a ↔ p ∣ a := by
  rw [prime_sq_dvd_mul_iff hp]
  constructor
  · intro h
    rcases h with h1 | h1 | ⟨h1, _⟩
    · exact Nat.dvd_trans (Nat.dvd_mul_right p p) h1
    · exact Nat.dvd_trans (Nat.dvd_mul_right p p) h1
    · exact h1
  · intro h; right; right; exact ⟨h, h⟩

-- ============================================================
-- Pointwise Identity for Every Prime p
-- ============================================================

theorem unitaryTerm_pointwise (p n m : Nat) :
    unitaryTerm p (n * m) + unitaryTerm p (Nat.gcd (n * n) m) + unitaryTerm p (Nat.gcd n (m * m)) =
    unitaryTerm p n + unitaryTerm p m := by
  classical
  unfold unitaryTerm
  by_cases hp : IsPrime p
  · have h_nm1 : p ∣ n * m ↔ p ∣ n ∨ p ∣ m := prime_dvd_mul_iff hp
    have h_nm2 : p * p ∣ n * m ↔ p * p ∣ n ∨ p * p ∣ m ∨ (p ∣ n ∧ p ∣ m) := prime_sq_dvd_mul_iff hp
    have h_g1_1 : p ∣ Nat.gcd (n * n) m ↔ p ∣ n ∧ p ∣ m := by
      rw [Nat.dvd_gcd_iff, prime_dvd_mul_iff hp, or_self]
    have h_g1_2 : p * p ∣ Nat.gcd (n * n) m ↔ p ∣ n ∧ p * p ∣ m := by
      rw [Nat.dvd_gcd_iff, prime_sq_dvd_sq_iff hp]
    have h_g2_1 : p ∣ Nat.gcd n (m * m) ↔ p ∣ n ∧ p ∣ m := by
      rw [Nat.dvd_gcd_iff, prime_dvd_mul_iff hp, or_self]
    have h_g2_2 : p * p ∣ Nat.gcd n (m * m) ↔ p * p ∣ n ∧ p ∣ m := by
      rw [Nat.dvd_gcd_iff, prime_sq_dvd_sq_iff hp]
    by_cases hn1 : p ∣ n
    · by_cases hn2 : p * p ∣ n
      · by_cases hm1 : p ∣ m
        · by_cases hm2 : p * p ∣ m <;>
          simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
        · have hm2 : ¬ (p * p ∣ m) := fun h => hm1 (Nat.dvd_trans (Nat.dvd_mul_right p p) h)
          simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
      · by_cases hm1 : p ∣ m
        · by_cases hm2 : p * p ∣ m <;>
          simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
        · have hm2 : ¬ (p * p ∣ m) := fun h => hm1 (Nat.dvd_trans (Nat.dvd_mul_right p p) h)
          simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
    · have hn2 : ¬ (p * p ∣ n) := fun h => hn1 (Nat.dvd_trans (Nat.dvd_mul_right p p) h)
      by_cases hm1 : p ∣ m
      · by_cases hm2 : p * p ∣ m <;>
        simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
      · have hm2 : ¬ (p * p ∣ m) := fun h => hm1 (Nat.dvd_trans (Nat.dvd_mul_right p p) h)
        simp [hp, hn1, hn2, hm1, hm2, h_nm1, h_nm2, h_g1_1, h_g1_2, h_g2_1, h_g2_2]
  · simp [hp]

-- ============================================================
-- Finite Sum Linearity & Truncation
-- ============================================================

theorem sumBelow_add (f g : Nat → Nat) (N : Nat) :
    sumBelow (fun k => f k + g k) N = sumBelow f N + sumBelow g N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumBelow, ih]; omega

theorem sumBelow_ext_zero (f : Nat → Nat) (a b : Nat) (hab : a ≤ b)
    (hzero : ∀ k, a ≤ k → k < b → f k = 0) :
    sumBelow f b = sumBelow f a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · simp only [sumBelow]
      rw [ih h (fun k hk1 hk2 => hzero k hk1 (by omega)), hzero b h (by omega), Nat.add_zero]
    · have : a = b + 1 := by omega
      subst this; rfl

theorem unitaryTerm_eq_zero_of_gt {p k : Nat} (hk : k > 0) (hgt : k < p) :
    unitaryTerm p k = 0 := by
  classical
  unfold unitaryTerm
  have hnd : ¬ (p ∣ k) := fun hd => by
    have := Nat.le_of_dvd hk hd
    omega
  simp [hnd]

theorem A063956_eq_sumBelow_of_le {k N : Nat} (hk : k > 0) (hle : k + 1 ≤ N) :
    A063956 k = sumBelow (fun p => unitaryTerm p k) N := by
  unfold A063956
  exact (sumBelow_ext_zero _ (k + 1) N hle (fun p hp _ => unitaryTerm_eq_zero_of_gt hk (by omega))).symm

-- ============================================================
-- Main Theorem: Velin Yanev's 2019 Conjecture on OEIS A063956
-- ============================================================

/-- **Theorem (Velin Yanev's 2019 Conjecture on OEIS A063956)**:
    For all positive integers `n` and `m`,
    `A063956 (n * m) = A063956 n + A063956 m - A063956 (gcd(n^2, m)) - A063956 (gcd(n, m^2))`. -/
theorem velin_yanev_A063956_conjecture (n m : Nat) (hn : n > 0) (hm : m > 0) :
    A063956 (n * m) =
      A063956 n + A063956 m - A063956 (Nat.gcd (n * n) m) - A063956 (Nat.gcd n (m * m)) := by
  have hnm : n * m > 0 := Nat.mul_pos hn hm
  have hg1_pos : Nat.gcd (n * n) m > 0 := Nat.gcd_pos_of_pos_right (n * n) hm
  have hg2_pos : Nat.gcd n (m * m) > 0 := Nat.gcd_pos_of_pos_left (m * m) hn
  have hle_n : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  have hle_m : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have hle_g1 : Nat.gcd (n * n) m ≤ n * m :=
    Nat.le_trans (Nat.le_of_dvd hm (Nat.gcd_dvd_right (n * n) m)) hle_m
  have hle_g2 : Nat.gcd n (m * m) ≤ n * m :=
    Nat.le_trans (Nat.le_of_dvd hn (Nat.gcd_dvd_left n (m * m))) hle_n
  let N := n * m + 1
  have hsum :
      sumBelow (fun p => unitaryTerm p (n * m) + unitaryTerm p (Nat.gcd (n * n) m) +
                         unitaryTerm p (Nat.gcd n (m * m))) N =
      sumBelow (fun p => unitaryTerm p n + unitaryTerm p m) N := by
    have hfun : (fun p => unitaryTerm p (n * m) + unitaryTerm p (Nat.gcd (n * n) m) +
                          unitaryTerm p (Nat.gcd n (m * m))) =
                (fun p => unitaryTerm p n + unitaryTerm p m) :=
      funext (fun p => unitaryTerm_pointwise p n m)
    rw [hfun]
  rw [sumBelow_add, sumBelow_add, sumBelow_add] at hsum
  rw [← A063956_eq_sumBelow_of_le hnm (Nat.le_refl N),
      ← A063956_eq_sumBelow_of_le hg1_pos (by omega),
      ← A063956_eq_sumBelow_of_le hg2_pos (by omega),
      ← A063956_eq_sumBelow_of_le hn (by omega),
      ← A063956_eq_sumBelow_of_le hm (by omega)] at hsum
  omega

#print axioms velin_yanev_A063956_conjecture
