# Lean 4 Formalization Exercises: Elementary OEIS Conjectures

A collection of Lean 4 formalization exercises covering elementary statements listed as `Conjecture` on the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/). Each proof is written from scratch in pure **Lean 4** (core library only — no Mathlib dependencies, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

> **Scope note:** Mathematically, these are elementary number-theory / combinatorics exercises (roughly Olympiad to undergraduate level) that happened to be marked as unproved on OEIS. In particular, the mathematical result behind **A397606** was already proved prior to its OEIS entry by M. A. Alekseyev, T. Amdeberhan, J. Shallit, and I. Vukusic ([arXiv:2505.08935](https://arxiv.org/abs/2505.08935), *Res. Number Theory* 12:52, 2026); `A397606.lean` is an independent Lean 4 formalization of that result.

## Formalized Exercises

| OEIS Sequence | Source & Status Note | Statement | Lean 4 File & Main Theorem |
| :--- | :--- | :--- | :--- |
| **[A030101](https://oeis.org/A030101)** | Velin Yanev (Sep 12, 2017) | `A030101(n) = 2*w(n) - 2*w(A053645(n)) - 1` for all `n > 0`, where `w = A264596` | [`A030101.lean`](A030101.lean) (`velin_yanev_A030101_conjecture`) |
| **[A063956](https://oeis.org/A063956)** | Velin Yanev (Feb 17, 2019) | `a(n*m) = a(n) + a(m) - a(gcd(n^2, m)) - a(gcd(n, m^2))` for all `n, m > 0` | [`A063956.lean`](A063956.lean) (`velin_yanev_A063956_conjecture`) |
| **[A258409](https://oeis.org/A258409)** | Gus Wiseman | `gcd { d - 1 : d divides n } = gcd { d_{i+1} - d_i }` for all `n >= 1` | [`A258409.lean`](A258409.lean) (`gus_wiseman_A258409_conjecture`) |
| **[A397606](https://oeis.org/A397606)** | OEIS A397606 (Jul 2026); proved in [Alekseyev et al., 2025/2026](https://arxiv.org/abs/2505.08935) | `a(2n) = 2^A005187(n)` and `a(2n+1) = max(1, a(2n)/2)` for all `n >= 0` | [`A397606.lean`](A397606.lean) (`oeis_A397606_even`, `oeis_A397606_odd`) |

## Proof Sketches

### 1. OEIS A030101 (Binary Reversal & Lexicographic Reversed-Binary Rank)

Write any `n > 0` as `n = 2^k + r` with `k = floor(log_2 n)` and `r = A053645(n) < 2^k`. Under binary reversal padded to `k + 1` bits, each `x` in `[0, 2^k)` maps to `2*rev_k(x)`, while each `2^k + y` (`0 <= y <= r`) maps to `2*rev_k(y) + 1`; in particular, `A030101(n) = 2*rev_k(r) + 1`.

Counting elements `j` in `{0, ..., n - 1}` preceding `n` in reversed-binary lexicographic order:

1. For `j` in `[0, 2^k)`: `2*rev_k(j) < 2*rev_k(r) + 1` iff `rev_k(j) <= rev_k(r)`. Since `rev_k` is a bijection on `[0, 2^k)`, there are exactly `rev_k(r) + 1` such values of `j`.
2. For `j = 2^k + y` with `0 <= y < r`: `2*rev_k(y) + 1 < 2*rev_k(r) + 1` iff `rev_k(y) < rev_k(r)`, which holds for exactly `w(r)` values of `y`.

Combining both halves gives `w(n) = rev_k(r) + 1 + w(r)`, and multiplying by 2 yields:

```
A030101(n) = 2*w(n) - 2*w(A053645(n)) - 1
```

### 2. OEIS A063956 (Sum of Unitary Prime Divisors)

Recall that `a(n) = A063956(n)` is the sum of primes `p` such that `p | n` and `p^2` does not divide `n` (i.e., `v_p(n) = 1`). Fix any prime `p` and let `x = v_p(n)`, `y = v_p(m)`. Checking the contribution of `p` to `a(n*m) + a(gcd(n^2, m)) + a(gcd(n, m^2)) = a(n) + a(m)`:

- `x = 0` or `y = 0`: the `gcd` terms have valuation `0`, leaving `v_p(n*m) = x + y`, so both sides contribute the same amount (`p` if `x + y = 1`, else `0`).
- `x = 1, y = 1`: `v_p(n*m) = 2`, while `min(2x, y) = 1` and `min(x, 2y) = 1`, so both sides contribute `2p`.
- `x = 1, y >= 2`: `v_p(n*m) >= 3`, `min(2x, y) = 2`, and `min(x, 2y) = 1`, so both sides contribute `p`.
- `x >= 2, y = 1`: symmetric to the previous case; both sides contribute `p`.
- `x >= 2, y >= 2`: all five valuations are `>= 2`, so both sides contribute `0`.

Summing over all primes `p` gives `a(n*m) = a(n) + a(m) - a(gcd(n^2, m)) - a(gcd(n, m^2))`.

### 3. OEIS A258409 (GCD of Shifted Divisors vs. Consecutive Divisor Differences)

Let `1 = d_1 < d_2 < ... < d_k = n` be the positive divisors of `n`. Any integer `g` dividing `d_i - 1` for all `i` also divides `(d_{i+1} - 1) - (d_i - 1) = d_{i+1} - d_i` for all `1 <= i < k`. Conversely, any `g` dividing all consecutive differences `d_{j+1} - d_j` divides the telescoping sum `Sum_{j=1..i-1} (d_{j+1} - d_j) = d_i - 1` for every `i`. Since `{ d_i - 1 }` and `{ d_{i+1} - d_i }` share the exact same set of common divisors, their greatest common divisors are equal. (In `A258409.lean`, this is proved generally for any non-decreasing list of natural numbers.)

### 4. OEIS A397606 (2-adic Denominators of Legendre Polynomial Values `P_n(2)`)

*Prior literature:* The equivalent valuation identity `v_2(P_n(2)) = (n mod 2) - v_2(n!)` was proved in M. A. Alekseyev, T. Amdeberhan, J. Shallit, and I. Vukusic, *"On the p-adic valuations of values of Legendre polynomials"*, [arXiv:2505.08935](https://arxiv.org/abs/2505.08935) (May 2025), published in *Research in Number Theory* **12**(2), Art. 52 (May 2026). Below is the self-contained proof formalized in `A397606.lean`.

By definition, `a(n) = denominator(A069835(n) / 2^n)` where `A069835(n) = Sum_{k=0..n} C(n, k)^2 * 3^k = 2^n * P_n(2)`.

1. **Formal Power Series Identity**: Expanding `((1 + X)(3 + X))^n = ((2 + X)^2 - 1)^n` in `Z[[X]]` and extracting the coefficient of `X^n` on both sides gives:
   ```
   A069835(n) = Sum_{k=0..floor(n/2)} (-1)^k * C(n, k) * C(2n - 2k, n) * 2^(n - 2k)
   ```
2. **Exact 2-adic Valuation**: Using Legendre's formula `v_2(m!) = m - s_2(m)` (where `s_2` is the binary digit sum) together with `k! * (n-k)! * (n-2k)! * C(n,k) * C(2n-2k,n) = (2n-2k)!`, the `s_2(2(n-k)) = s_2(n-k)` terms cancel identically, giving the exact 2-adic valuation of the `k`-th term:
   ```
   E(n, k) = (n - 2k) + s_2(k) + s_2(n - 2k)
   ```
3. **Unique Minimal Valuation**: By subadditivity of binary digit sum (`s_2(a) + s_2(b) >= s_2(a + b)`):
   - For `n = 2m`: `E(2m, m) = s_2(m)`, whereas for all `k < m`, `E(2m, k) = 2(m - k) + s_2(k) + s_2(m - k) >= s_2(m) + 2`. Thus `v_2(A069835(2m)) = s_2(m)`, so `a(2m) = 2^(2m - s_2(m)) = 2^A005187(m)`.
   - For `n = 2m + 1`: `E(2m+1, m) = s_2(m) + 2`, whereas for all `k < m`, `E(2m+1, k) >= s_2(m) + 4`. Thus `v_2(A069835(2m+1)) = s_2(m) + 2`, so `a(2m+1) = 2^max(0, 2m - s_2(m) - 1) = max(1, a(2m) / 2)`.

## How to Verify Locally

Requires any recent Lean 4 toolchain (tested on **Lean 4.37.1**):

```bash
lean A030101.lean
lean A063956.lean
lean A258409.lean
lean A397606.lean
```

Each file compiles with exit code `0`, zero warnings, zero `sorry`, and prints its exact axiom footprint via `#print axioms`.
