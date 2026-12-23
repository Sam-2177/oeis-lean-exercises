-- Proof of Gus Wiseman's Conjecture on OEIS A258409
-- Statement (OEIS A258409):
--   Let A258409(n) = gcd { d - 1 : d ∣ n }.
--   Conjecture: A258409(n) = gcd of the differences between consecutive divisors of n.
-- Verified in Lean 4.37.1 (core Lean, zero sorry, standard axioms only).

/-- Greatest common divisor of a list of natural numbers (with `listGcd [] = 0`). -/
def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

/-- Consecutive differences of a list of natural numbers. -/
def consecutiveDiffs : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => (y - x) :: consecutiveDiffs (y :: rest)

/-- Positive divisors of `n` in strictly increasing order (`1, ..., n`). -/
def divisors (n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter (fun d => n % d == 0)

/-- OEIS A258409(n): gcd of `d - 1` over all positive divisors `d` of `n`. -/
def A258409 (n : Nat) : Nat :=
  listGcd ((divisors n).map (· - 1))

/-- RHS of the conjecture: gcd of consecutive divisor differences of `n`. -/
def consecutiveDivisorDiffGcd (n : Nat) : Nat :=
  listGcd (consecutiveDiffs (divisors n))

-- Sanity checks against OEIS A258409 (a(1)=0, a(2)=1, a(3)=2, a(4)=1, a(5)=4, a(6)=1, a(7)=6, a(9)=2, a(15)=2)
theorem check_A258409 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 21, 25].map A258409 =
    [0, 1, 2, 1, 4, 1, 6, 1, 2, 1, 2, 2, 4] := by decide

-- ============================================================
-- Divisibility characterization of `listGcd`
-- ============================================================

theorem dvd_listGcd_iff (g : Nat) (xs : List Nat) :
    g ∣ listGcd xs ↔ ∀ x ∈ xs, g ∣ x := by
  induction xs with
  | nil => simp [listGcd]
  | cons a xs ih =>
    simp only [listGcd, Nat.dvd_gcd_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem listGcd_eq_of_dvd_iff {xs ys : List Nat}
    (h : ∀ g, (∀ x ∈ xs, g ∣ x) ↔ (∀ y ∈ ys, g ∣ y)) :
    listGcd xs = listGcd ys := by
  apply Nat.dvd_antisymm
  · rw [dvd_listGcd_iff]
    exact (h (listGcd xs)).mp ((dvd_listGcd_iff (listGcd xs) xs).mp (Nat.dvd_refl _))
  · rw [dvd_listGcd_iff]
    exact (h (listGcd ys)).mpr ((dvd_listGcd_iff (listGcd ys) ys).mp (Nat.dvd_refl _))

-- ============================================================
-- Non-decreasing list predicate & core equivalence
-- ============================================================

inductive NonDec : List Nat → Prop
  | nil : NonDec []
  | single (x : Nat) : NonDec [x]
  | cons {x y : Nat} {rest : List Nat} (hxy : x ≤ y) (hrest : NonDec (y :: rest)) :
      NonDec (x :: y :: rest)

theorem NonDec.le_of_mem {a : Nat} {rest : List Nat} (h : NonDec (a :: rest)) :
    ∀ x ∈ rest, a ≤ x := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b tail ih =>
    cases h with
    | cons hab htail =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hab
      · exact Nat.le_trans hab (ih htail x hxt)

theorem dvd_consecutiveDiffs_of_dvd_shifted (g a : Nat) (rest : List Nat)
    (hnd : NonDec (a :: rest))
    (hdvd : ∀ x ∈ a :: rest, g ∣ x - a) :
    ∀ d ∈ consecutiveDiffs (a :: rest), g ∣ d := by
  induction rest generalizing a with
  | nil => intro d hd; cases hd
  | cons b tail ih =>
    match hnd with
    | NonDec.cons hab htail =>
      intro d hd
      simp only [consecutiveDiffs, List.mem_cons] at hd
      rcases hd with rfl | hdt
      · exact hdvd b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      · have hgb : g ∣ b - a := hdvd b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        apply ih b htail _ d hdt
        intro x hx
        have hax : g ∣ x - a := hdvd x (List.mem_cons_of_mem a hx)
        have hbx : b ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact Nat.le_refl _
          · exact NonDec.le_of_mem htail x hxt
        have hsplit : x - a = (b - a) + (x - b) := by omega
        rw [hsplit] at hax
        exact (Nat.dvd_add_right hgb).mp hax

theorem dvd_shifted_of_dvd_consecutiveDiffs (g a : Nat) (rest : List Nat)
    (hnd : NonDec (a :: rest))
    (hdvd : ∀ d ∈ consecutiveDiffs (a :: rest), g ∣ d) :
    ∀ x ∈ a :: rest, g ∣ x - a := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hnil
    · simp
    · cases hnil
  | cons b tail ih =>
    match hnd with
    | NonDec.cons hab htail =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxb
      · simp
      · have hba : g ∣ b - a := hdvd (b - a) (List.mem_cons_self ..)
        have htail_dvd : ∀ d ∈ consecutiveDiffs (b :: tail), g ∣ d :=
          fun d hd => hdvd d (List.mem_cons_of_mem (b - a) hd)
        have hxb_dvd : g ∣ x - b := ih b htail htail_dvd x hxb
        have hbx : b ≤ x := by
          rcases List.mem_cons.mp hxb with rfl | hxt
          · exact Nat.le_refl _
          · exact NonDec.le_of_mem htail x hxt
        have hsplit : x - a = (b - a) + (x - b) := by omega
        rw [hsplit]
        exact Nat.dvd_add hba hxb_dvd

/-- General theorem: for any non-decreasing list starting with `a`,
    `gcd { x - a : x ∈ a :: rest } = gcd (consecutiveDiffs (a :: rest))`. -/
theorem listGcd_sub_eq_consecutiveDiffs (a : Nat) (rest : List Nat) (hnd : NonDec (a :: rest)) :
    listGcd ((a :: rest).map (· - a)) = listGcd (consecutiveDiffs (a :: rest)) := by
  apply listGcd_eq_of_dvd_iff
  intro g
  constructor
  · intro h
    apply dvd_consecutiveDiffs_of_dvd_shifted g a rest hnd
    intro x hx
    exact h (x - a) (List.mem_map_of_mem hx)
  · intro h y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact dvd_shifted_of_dvd_consecutiveDiffs g a rest hnd h x hx

-- ============================================================
-- `divisors n` is non-decreasing and begins with `1` for `n ≥ 1`
-- ============================================================

theorem NonDec_filter {xs : List Nat} (P : Nat → Bool) (h : NonDec xs) :
    NonDec (xs.filter P) := by
  induction xs with
  | nil => exact NonDec.nil
  | cons a tail ih =>
    have htail : NonDec tail := by
      cases h with
      | single _ => exact NonDec.nil
      | cons _ hr => exact hr
    have hle : ∀ x ∈ tail, a ≤ x := NonDec.le_of_mem h
    simp only [List.filter]
    cases hPa : P a
    · exact ih htail
    · have ih_res := ih htail
      cases hflt : tail.filter P with
      | nil => exact NonDec.single a
      | cons b rest =>
        rw [hflt] at ih_res
        have hb_mem : b ∈ tail := (List.mem_filter.mp (by rw [hflt]; exact List.mem_cons_self ..)).1
        exact NonDec.cons (hle b hb_mem) ih_res

theorem NonDec_range_map_succ (k : Nat) :
    ∀ start : Nat, NonDec ((List.range k).map (· + start)) := by
  induction k with
  | zero => intro _; exact NonDec.nil
  | succ k ih =>
    intro start
    have hstep : (List.range (k + 1)).map (· + start) =
        start :: (List.range k).map (· + (start + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      omega
    rw [hstep]
    have htail := ih (start + 1)
    cases hEq : (List.range k).map (· + (start + 1)) with
    | nil => exact NonDec.single start
    | cons b rest =>
      rw [hEq] at htail
      have hb_ge : start + 1 ≤ b := by
        have hb_mem : b ∈ (List.range k).map (· + (start + 1)) := by
          rw [hEq]; exact List.mem_cons_self ..
        rcases List.mem_map.mp hb_mem with ⟨x, _, rfl⟩
        omega
      exact NonDec.cons (by omega) htail

theorem divisors_head_one (n : Nat) (hn : n ≥ 1) :
    ∃ rest, divisors n = 1 :: rest := by
  unfold divisors
  cases n with
  | zero => omega
  | succ m =>
    have hstep : (List.range (m + 1)).map (· + 1) =
        1 :: (List.range m).map (· + 2) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [hstep]
    simp [List.filter, Nat.mod_one]

/-- **Theorem (Gus Wiseman's Conjecture on OEIS A258409)**:
    For every positive integer `n ≥ 1`,
    `gcd { d - 1 : d ∣ n } = gcd (consecutive differences of divisors of n)`. -/
theorem gus_wiseman_A258409_conjecture (n : Nat) (hn : n ≥ 1) :
    A258409 n = consecutiveDivisorDiffGcd n := by
  unfold A258409 consecutiveDivisorDiffGcd
  have hnd : NonDec (divisors n) :=
    NonDec_filter _ (NonDec_range_map_succ n 1)
  rcases divisors_head_one n hn with ⟨rest, hdiv⟩
  rw [hdiv] at hnd ⊢
  exact listGcd_sub_eq_consecutiveDiffs 1 rest hnd

#print axioms gus_wiseman_A258409_conjecture
