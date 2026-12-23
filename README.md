# OEIS Conjectures Proved in Lean 4

Machine-verified proofs of two previously open conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/), formalized from scratch in **Lean 4.37.1** (core Lean only, **no Mathlib required**, **zero `sorry`**, and **standard axioms only**: `propext`, `Classical.choice`, `Quot.sound`).

## Summary of Proved Conjectures

| OEIS Sequence | Conjecture Author & Date | Statement | Lean 4 File & Main Theorem |
| :--- | :--- | :--- | :--- |
| **[A030101](https://oeis.org/A030101)** | Velin Yanev (Sep 12, 2017) | `A030101(n) = 2*w(n) - 2*w(A053645(n)) - 1` for all `n > 0`, where `w = A264596` | `A030101.lean` (`velin_yanev_A030101_conjecture`) |
| **[A063956](https://oeis.org/A063956)** | Velin Yanev (Feb 17, 2019) | `a(n*m) = a(n) + a(m) - a(gcd(n^2, m)) - a(gcd(n, m^2))` for all `n, m > 0` | `A063956.lean` (`velin_yanev_A063956_conjecture`) |

---

## Proof Sketches

### 1. OEIS A030101 (Binary Reversal & Lexicographic Reversed-Binary Rank)

Write any `n > 0` as `n = 2^m + r` with `m = ⌊log₂(n)⌋` and `r = A053645(n) < 2^m`. Under binary reversal padded to `m + 1` bits, each `k ∈ [0, 2^m)` maps to `2 * rev_m(k)`, while each `2^m + j` (`0 ≤ j ≤ r`) maps to `2 * rev_m(j) + 1`; in particular, `A030101(n) = 2 * rev_m(r) + 1`.

Counting elements `k ∈ {0, ..., n - 1}` preceding `n` in reversed-binary lexicographic order:
1. For `k ∈ [0, 2^m)`: `2 * rev_m(k) < 2 * rev_m(r) + 1` ⟺ `rev_m(k) ≤ rev_m(r)`. Since `rev_m` is an involution (bijection) on `[0, 2^m)`, there are exactly `rev_m(r) + 1` such values of `k`.
2. For `k = 2^m + j` with `0 ≤ j < r`: `2 * rev_m(j) + 1 < 2 * rev_m(r) + 1` ⟺ `rev_m(j) < rev_m(r)`, which holds for exactly `w(r)` values of `j`.

Combining both halves gives `w(n) = rev_m(r) + 1 + w(r)`, and multiplying by `2` yields:

```text
A030101(n) = 2 * w(n) - 2 * w(A053645(n)) - 1
```

### 2. OEIS A063956 (Sum of Unitary Prime Divisors)

Recall that `a(x) = A063956(x)` is the sum of primes `p` such that `p ∣ x` and `p^2 ∤ x` (i.e., `v_p(x) = 1`). Fix any prime `p` and let `e = v_p(n)`, `f = v_p(m)`. Checking the contribution of `p` to `a(n*m) + a(gcd(n^2, m)) + a(gcd(n, m^2)) = a(n) + a(m)`:
- If `e = 0` or `f = 0`: both `gcd` terms have `p`-adic valuation `0`, and both sides contribute `[e + f = 1] * p`.
- If `e = f = 1`: LHS gives `0 + p + p`, RHS gives `p + p`.
- If `e = 1, f ≥ 2` (or symmetrically `f = 1, e ≥ 2`): `v_p(gcd(n^2, m)) = min(2, f) = 2` and `v_p(gcd(n, m^2)) = min(1, 2f) = 1`, so both sides contribute `p`.
- If `e ≥ 2` and `f ≥ 2`: all five terms have valuation `≥ 2` and contribute `0`.

Summing over all primes `p ≤ n*m` proves the identity for all `n, m > 0`.

---

## Local Verification

Both files require only core Lean 4 (tested on **Lean 4.37.1**):

```bash
lean A030101.lean
lean A063956.lean
```

Expected output:

```text
'velin_yanev_A030101_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'velin_yanev_A063956_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```
