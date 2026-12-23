-- Proof of Velin Yanev's 2017 Conjecture on OEIS A030101
-- Statement (OEIS A030101, Sep 12 2017):
--   For all n > 0: A030101(n) = 2 * A264596(n) - 2 * A264596(A053645(n)) - 1.
-- Verified in Lean 4.37.1 (core Lean, zero sorry, standard axioms only).

/-- Reverse the lowest `len` binary digits of `n`. -/
def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) * 2 ^ k + revBits k (n / 2)

/-- Binary bit-length of `n`: `bitLen 0 = 0`, `bitLen n = Nat.log2 n + 1` for `n > 0`. -/
def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- OEIS A030101: reverse the binary digits of `n`. -/
def A030101 (n : Nat) : Nat :=
  revBits (bitLen n) n

/-- OEIS A053645: distance to the largest power of 2 ≤ n (`n - 2^(Nat.log2 n)`). -/
def A053645 (n : Nat) : Nat :=
  if n = 0 then 0 else n - 2 ^ (Nat.log2 n)

/-- Count of `k < limit` satisfying predicate `P`. -/
def countBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow P n + (if P n then 1 else 0)

/-- OEIS A264596: 0-based position of `n` when `{0, 1, ..., n}` are written backwards
    in binary (with trailing zeros padded to equal width) and sorted lexicographically. -/
def A264596 (n : Nat) : Nat :=
  countBelow (fun k => decide (revBits (bitLen n) k < revBits (bitLen n) n)) n

-- ============================================================
-- Sanity checks against published OEIS values
-- ============================================================
theorem check_A030101 :
    [0, 1, 2, 3, 4, 5, 6, 7, 100].map A030101 = [0, 1, 1, 3, 1, 5, 3, 7, 19] := by decide

theorem check_A264596 :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map A264596 = [0, 1, 1, 3, 1, 4, 3, 7, 1, 6, 4] := by decide

theorem check_A053645 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9].map A053645 = [0, 0, 1, 0, 1, 2, 3, 0, 1] := by decide

-- ============================================================
-- Core bit-reversal lemmas
-- ============================================================

theorem revBits_lt (k n : Nat) : revBits k n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [revBits]
  | succ k ih =>
    rw [revBits]
    have h2 : revBits k (n / 2) < 2 ^ k := ih (n / 2)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

theorem revBits_succ_of_lt (k n : Nat) (hn : n < 2 ^ k) :
    revBits (k + 1) n = 2 * revBits k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    have hdiv : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    have hL : revBits (k + 2) n = (n % 2) * 2 ^ (k + 1) + revBits (k + 1) (n / 2) := rfl
    have hR : revBits (k + 1) n = (n % 2) * 2 ^ k + revBits k (n / 2) := rfl
    rw [hL, hR, ih (n / 2) hdiv, Nat.pow_succ]
    have h1 : n % 2 * (2 ^ k * 2) = 2 * (n % 2 * 2 ^ k) := by
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm (n % 2) 2, Nat.mul_assoc]
    omega

theorem revBits_add_width (d k n : Nat) (hn : n < 2 ^ k) :
    revBits (k + d) n = 2 ^ d * revBits k n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : n < 2 ^ (k + d) := by
      have hle : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hstep : k + (d + 1) = (k + d) + 1 := by omega
    rw [hstep, revBits_succ_of_lt (k + d) n hlt, ih, Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]

theorem revBits_add_pow2 (m r : Nat) (hr : r < 2 ^ m) :
    revBits (m + 1) (2 ^ m + r) = 2 * revBits m r + 1 := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; rfl
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hmod : (2 ^ (m + 1) + r) % 2 = r % 2 := by rw [hpow]; omega
    have hdiv : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by rw [hpow]; omega
    have hr2 : r / 2 < 2 ^ m := by omega
    have hL : revBits (m + 2) (2 ^ (m + 1) + r) =
        ((2 ^ (m + 1) + r) % 2) * 2 ^ (m + 1) + revBits (m + 1) ((2 ^ (m + 1) + r) / 2) := rfl
    have hR : revBits (m + 1) r = (r % 2) * 2 ^ m + revBits m (r / 2) := rfl
    rw [hL, hR, hmod, hdiv, ih (r / 2) hr2, hpow]
    have h1 : r % 2 * (2 * 2 ^ m) = 2 * (r % 2 * 2 ^ m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (r % 2) 2, Nat.mul_assoc]
    omega

theorem revBits_mod_two (k n : Nat) :
    revBits (k + 1) n % 2 = (n / 2 ^ k) % 2 := by
  induction k generalizing n with
  | zero => simp [revBits]
  | succ k ih =>
    have hL : revBits (k + 2) n = (n % 2) * 2 ^ (k + 1) + revBits (k + 1) (n / 2) := rfl
    rw [hL]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h2mul : (n % 2) * 2 ^ (k + 1) = 2 * ((n % 2) * 2 ^ k) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (n % 2) 2, Nat.mul_assoc]
    rw [h2mul, Nat.mul_add_mod, ih (n / 2)]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]

theorem revBits_div_two (k n : Nat) :
    revBits (k + 1) n / 2 = revBits k n := by
  induction k generalizing n with
  | zero =>
    simp only [revBits, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    omega
  | succ k ih =>
    have hL : revBits (k + 2) n = (n % 2) * 2 ^ (k + 1) + revBits (k + 1) (n / 2) := rfl
    have hR : revBits (k + 1) n = (n % 2) * 2 ^ k + revBits k (n / 2) := rfl
    rw [hL, hR]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h2mul : (n % 2) * 2 ^ (k + 1) = 2 * ((n % 2) * 2 ^ k) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (n % 2) 2, Nat.mul_assoc]
    rw [h2mul, Nat.mul_add_div (by omega), ih (n / 2)]

theorem revBits_mod_pow2 (k n : Nat) :
    revBits k (n % 2 ^ k) = revBits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hL : revBits (k + 1) (n % 2 ^ (k + 1)) =
        (n % 2 ^ (k + 1) % 2) * 2 ^ k + revBits k (n % 2 ^ (k + 1) / 2) := rfl
    have hR : revBits (k + 1) n = (n % 2) * 2 ^ k + revBits k (n / 2) := rfl
    rw [hL, hR]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hm1 : (n % 2 ^ (k + 1)) % 2 = n % 2 := by
      rw [hpow]
      exact Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 2 (2 ^ k))
    have hd1 : (n % 2 ^ (k + 1)) / 2 = (n / 2) % 2 ^ k := by
      rw [hpow]
      exact Nat.mod_mul_right_div_self n 2 (2 ^ k)
    rw [hm1, hd1, ih (n / 2)]

theorem revBits_involution (k n : Nat) (hn : n < 2 ^ k) :
    revBits k (revBits k n) = n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    have hstep : revBits (k + 1) (revBits (k + 1) n) =
        (revBits (k + 1) n % 2) * 2 ^ k + revBits k (revBits (k + 1) n / 2) := rfl
    rw [hstep, revBits_mod_two, revBits_div_two]
    rw [← revBits_mod_pow2 k n, ih (n % 2 ^ k) (Nat.mod_lt n (Nat.two_pow_pos k))]
    have hq : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
      rw [Nat.mul_comm, ← Nat.pow_succ]
      exact hn
    rw [Nat.mod_eq_of_lt hq]
    have hdm := Nat.div_add_mod n (2 ^ k)
    rw [Nat.mul_comm] at hdm
    exact hdm

-- ============================================================
-- Counting lemmas
-- ============================================================

theorem countBelow_ext (P Q : Nat → Bool) (n : Nat)
    (h : ∀ k, k < n → P k = Q k) :
    countBelow P n = countBelow Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem countBelow_add (P : Nat → Bool) (a b : Nat) :
    countBelow P (a + b) = countBelow P a + countBelow (fun j => P (a + j)) b := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, countBelow, countBelow, ih]
    omega

theorem countBelow_revBits_lt (k t : Nat) (ht : t ≤ 2 ^ k) :
    countBelow (fun j => decide (revBits k j < t)) (2 ^ k) = t := by
  induction t with
  | zero =>
    rw [countBelow_ext _ (fun _ => false) (2 ^ k)]
    · clear ht
      generalize 2 ^ k = M
      induction M with
      | zero => rfl
      | succ M ih => simp [countBelow, ih]
    · intro j _; simp
  | succ t ih =>
    have ht' : t ≤ 2 ^ k := by omega
    have huniq : ∀ N, countBelow (fun j => decide (revBits k j < t + 1)) N =
        countBelow (fun j => decide (revBits k j < t)) N +
        countBelow (fun j => decide (revBits k j = t)) N := by
      intro N
      induction N with
      | zero => rfl
      | succ N ihN =>
        simp only [countBelow]
        by_cases h1 : revBits k N < t
        · have h2 : revBits k N < t + 1 := by omega
          have h3 : ¬ (revBits k N = t) := by omega
          simp [h1, h2, h3, ihN]; omega
        · by_cases h2 : revBits k N = t
          · have h3 : revBits k N < t + 1 := by omega
            simp [h2, ihN]; omega
          · have h3 : ¬ (revBits k N < t + 1) := by omega
            simp [h1, h2, h3, ihN]
    rw [huniq (2 ^ k), ih ht']
    have h_eq : ∀ j, j < 2 ^ k → decide (revBits k j = t) = decide (j = revBits k t) := by
      intro j hj
      by_cases h : revBits k j = t
      · have hjeq : j = revBits k t := by rw [← h, revBits_involution k j hj]
        simp [hjeq, revBits_involution k t (by omega)]
      · have hjne : ¬ (j = revBits k t) := by
          intro hjeq; apply h; rw [hjeq, revBits_involution k t (by omega)]
        simp [h, hjne]
    rw [countBelow_ext _ _ (2 ^ k) h_eq]
    have hsingle : ∀ (a N : Nat), a < N → countBelow (fun j => decide (j = a)) N = 1 := by
      intro a N ha
      induction N with
      | zero => omega
      | succ N ihN =>
        simp only [countBelow]
        by_cases h : N = a
        · subst h
          have hzero : countBelow (fun j => decide (j = N)) N = 0 := by
            rw [countBelow_ext _ (fun _ => false) N]
            · generalize N = M
              induction M with
              | zero => rfl
              | succ M ihM => simp [countBelow, ihM]
            · intro j hj; simp [show j ≠ N by omega]
          simp [hzero]
        · have ha' : a < N := by omega
          simp [h, ihN ha']
    rw [hsingle (revBits k t) (2 ^ k) (revBits_lt k t)]

-- ============================================================
-- Main Theorem: Velin Yanev's Conjecture on OEIS A030101
-- ============================================================

theorem log2_bounds (n : Nat) (hn : n > 0) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  constructor
  · exact (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  · exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

theorem bitLen_pow2_add (m r : Nat) (hr : r < 2 ^ m) :
    bitLen (2 ^ m + r) = m + 1 := by
  have hpos : 2 ^ m + r ≠ 0 := by
    have := Nat.two_pow_pos m; omega
  simp only [bitLen, hpos, ↓reduceIte]
  have hge : 2 ^ m ≤ 2 ^ m + r := by omega
  have hlt : 2 ^ m + r < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  have h1 : m ≤ Nat.log2 (2 ^ m + r) := (Nat.le_log2 hpos).mpr hge
  have h2 : Nat.log2 (2 ^ m + r) < m + 1 := (Nat.log2_lt hpos).mpr hlt
  omega

theorem A264596_split (m r : Nat) (hr : r < 2 ^ m) :
    A264596 (2 ^ m + r) = (revBits m r + 1) + A264596 r := by
  unfold A264596
  rw [bitLen_pow2_add m r hr]
  rw [countBelow_add]
  have hpart1 :
      countBelow (fun k => decide (revBits (m + 1) k < revBits (m + 1) (2 ^ m + r))) (2 ^ m) =
      revBits m r + 1 := by
    rw [countBelow_ext _ (fun k => decide (revBits m k < revBits m r + 1)) (2 ^ m)]
    · exact countBelow_revBits_lt m (revBits m r + 1) (revBits_lt m r)
    · intro k hk
      rw [revBits_succ_of_lt m k hk, revBits_add_pow2 m r hr]
      by_cases h : revBits m k < revBits m r + 1
      · simp [h, show 2 * revBits m k < 2 * revBits m r + 1 by omega]
      · simp [h, show ¬ (2 * revBits m k < 2 * revBits m r + 1) by omega]
  have hpart2 :
      countBelow (fun j => decide (revBits (m + 1) (2 ^ m + j) < revBits (m + 1) (2 ^ m + r))) r =
      countBelow (fun j => decide (revBits (bitLen r) j < revBits (bitLen r) r)) r := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rfl
    · have hbr_le : bitLen r ≤ m := by
        have hpos : r ≠ 0 := by omega
        simp only [bitLen, hpos, ↓reduceIte]
        have : Nat.log2 r < m := (Nat.log2_lt hpos).mpr hr
        omega
      have hr_lt : r < 2 ^ bitLen r := by
        have hpos : r ≠ 0 := by omega
        simp only [bitLen, hpos, ↓reduceIte]
        exact (log2_bounds r hrpos).2
      let d := m - bitLen r
      have hdiff : m = bitLen r + d := by omega
      apply countBelow_ext
      intro j hj
      rw [revBits_add_pow2 m j (by omega), revBits_add_pow2 m r hr]
      have hj_lt : j < 2 ^ bitLen r := by omega
      have hscale_j : revBits m j = 2 ^ d * revBits (bitLen r) j := by
        rw [hdiff]; exact revBits_add_width d (bitLen r) j hj_lt
      have hscale_r : revBits m r = 2 ^ d * revBits (bitLen r) r := by
        rw [hdiff]; exact revBits_add_width d (bitLen r) r hr_lt
      rw [hscale_j, hscale_r]
      have h2pos : 0 < 2 ^ d := Nat.two_pow_pos d
      by_cases h : revBits (bitLen r) j < revBits (bitLen r) r
      · have hmul : 2 ^ d * revBits (bitLen r) j < 2 ^ d * revBits (bitLen r) r :=
          Nat.mul_lt_mul_of_pos_left h h2pos
        simp [h, show 2 * (2 ^ d * revBits (bitLen r) j) + 1 <
                      2 * (2 ^ d * revBits (bitLen r) r) + 1 by omega]
      · have hge : revBits (bitLen r) r ≤ revBits (bitLen r) j := by omega
        have hmul : 2 ^ d * revBits (bitLen r) r ≤ 2 ^ d * revBits (bitLen r) j :=
          Nat.mul_le_mul_left _ hge
        simp [h, show ¬ (2 * (2 ^ d * revBits (bitLen r) j) + 1 <
                         2 * (2 ^ d * revBits (bitLen r) r) + 1) by omega]
  rw [hpart1, hpart2]

/-- **Theorem (Velin Yanev's 2017 Conjecture on OEIS A030101)**:
    For every positive integer `n`,
    `A030101(n) = 2 * A264596(n) - 2 * A264596(A053645(n)) - 1`. -/
theorem velin_yanev_A030101_conjecture (n : Nat) (hn : n > 0) :
    A030101 n = 2 * A264596 n - 2 * A264596 (A053645 n) - 1 := by
  have hne : n ≠ 0 := by omega
  have ⟨hge, hlt⟩ := log2_bounds n hn
  have hpow : 2 ^ (Nat.log2 n + 1) = 2 ^ Nat.log2 n + 2 ^ Nat.log2 n := by
    rw [Nat.pow_succ]; omega
  have hr : n - 2 ^ Nat.log2 n < 2 ^ Nat.log2 n := by omega
  have hn_eq : n = 2 ^ Nat.log2 n + (n - 2 ^ Nat.log2 n) := by omega
  have hA053 : A053645 n = n - 2 ^ Nat.log2 n := by simp [A053645, hne]
  have hA030 : A030101 n = 2 * revBits (Nat.log2 n) (n - 2 ^ Nat.log2 n) + 1 := by
    conv => lhs; rw [hn_eq]
    unfold A030101
    rw [bitLen_pow2_add (Nat.log2 n) (n - 2 ^ Nat.log2 n) hr,
        revBits_add_pow2 (Nat.log2 n) (n - 2 ^ Nat.log2 n) hr]
  have hA264 : A264596 n = (revBits (Nat.log2 n) (n - 2 ^ Nat.log2 n) + 1) +
      A264596 (n - 2 ^ Nat.log2 n) := by
    conv => lhs; rw [hn_eq]
    exact A264596_split (Nat.log2 n) (n - 2 ^ Nat.log2 n) hr
  rw [hA030, hA264, hA053]
  omega

#print axioms velin_yanev_A030101_conjecture
