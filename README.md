# OEIS Conjectures Proved in Lean 4

Machine-verified proofs of two previously open conjectures from the [On-Line Encyclopedia of Integer Sequences (OEIS)](https://oeis.org/), formalized from scratch in **Lean 4.37.1** (core Lean only, **no Mathlib required**, **zero `sorry`**, and **standard axioms only**: `propext`, `Classical.choice`, `Quot.sound`).

## Summary of Proved Conjectures

| OEIS Sequence | Conjecture Author & Date | Statement | Lean 4 File & Main Theorem |
| :--- | :--- | :--- | :--- |
| **[A030101](https://oeis.org/A030101)** | Velin Yanev (Sep 12, 2017) | $\operatorname{A030101}(n) = 2w(n) - 2w(\operatorname{A053645}(n)) - 1$ for all $n > 0$, where $w = \operatorname{A264596}$ | `A030101.lean` (`velin_yanev_A030101_conjecture`) |
| **[A063956](https://oeis.org/A063956)** | Velin Yanev (Feb 17, 2019) | $a(nm) = a(n) + a(m) - a(\gcd(n^2, m)) - a(\gcd(n, m^2))$ for all $n, m > 0$ | `A063956.lean` (`velin_yanev_A063956_conjecture`) |

---

## Proof Sketches

### 1. OEIS A030101 (Binary Reversal & Lexicographic Reversed-Binary Rank)
Write any $n > 0$ as $n = 2^m + r$ with $m = \lfloor \log_2 n \rfloor$ and $r = \operatorname{A053645}(n) < 2^m$. Under binary reversal padded to $m+1$ bits, each $k \in [0, 2^m)$ maps to $2\,\mathrm{rev}_m(k)$, while each $2^m + j$ ($0 \le j \le r$) maps to $2\,\mathrm{rev}_m(j) + 1$; in particular, $\operatorname{A030101}(n) = 2\,\mathrm{rev}_m(r) + 1$.

Counting elements $k \in \{0, \dots, n - 1\}$ preceding $n$ in reversed-binary lexicographic order:
1. For $k \in [0, 2^m)$: $2\,\mathrm{rev}_m(k) < 2\,\mathrm{rev}_m(r) + 1 \iff \mathrm{rev}_m(k) \le \mathrm{rev}_m(r)$. Since $\mathrm{rev}_m$ is an involution (bijection) on $[0, 2^m)$, there are exactly $\mathrm{rev}_m(r) + 1$ such values of $k$.
2. For $k = 2^m + j$ with $0 \le j < r$: $2\,\mathrm{rev}_m(j) + 1 < 2\,\mathrm{rev}_m(r) + 1 \iff \mathrm{rev}_m(j) < \mathrm{rev}_m(r)$, which holds for exactly $w(r)$ values of $j$.

Combining both halves gives $w(n) = \mathrm{rev}_m(r) + 1 + w(r)$, and multiplying by $2$ yields:
$$\operatorname{A030101}(n) = 2w(n) - 2w(\operatorname{A053645}(n)) - 1.$$

### 2. OEIS A063956 (Sum of Unitary Prime Divisors)
Recall that $a(x) = \operatorname{A063956}(x)$ is the sum of primes $p$ such that $p \mid x$ and $p^2 \nmid x$ (i.e., $v_p(x) = 1$). Fix any prime $p$ and let $e = v_p(n), f = v_p(m)$. Checking the contribution of $p$ to $a(nm) + a(\gcd(n^2, m)) + a(\gcd(n, m^2)) = a(n) + a(m)$:
- If $e = 0$ or $f = 0$: both $\gcd$ terms have $p$-adic valuation $0$, and both sides contribute $[e + f = 1] \cdot p$.
- If $e = f = 1$: LHS gives $0 + p + p$, RHS gives $p + p$.
- If $e = 1, f \ge 2$ (or symmetrically $f = 1, e \ge 2$): $v_p(\gcd(n^2, m)) = \min(2, f) = 2$ and $v_p(\gcd(n, m^2)) = \min(1, 2f) = 1$, so both sides contribute $p$.
- If $e \ge 2$ and $f \ge 2$: all five terms have valuation $\ge 2$ and contribute $0$.

Summing over all primes $p \le nm$ proves the identity for all $n, m > 0$.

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
