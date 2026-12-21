module

public import Mathlab.Erdos700.Upstream

/-!
# Proved solution

Restates `f` verbatim from `Challenge.lean` and derives each of the six theorems from the proofs in
`Mathlab/Erdos700/Upstream.lean` (namespace `Mathlab.Erdos700.Upstream`), where `f` is the same
definition, so each bridge is by definitional unfolding.
-/

@[expose] public section

namespace Erdos700

open Finset

/-- `f n = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. (The infimum is `0` when the range is empty, i.e.
`n < 4`.) -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- Let $d \ge 2$ and let $q > d$ be prime. Then
$$f(dq) = \min_{1 \le j \le d/2} \gcd\Bigl(d, \binom{dq}{jq}\Bigr).$$
So only the indices $k = jq$ matter for $n = dq$. If $q \nmid k$, then $q \mid \binom{dq}{k}$,
because $k \binom{dq}{k} = dq \binom{dq-1}{k-1}$; hence $\gcd(dq, \binom{dq}{k}) \ge q > d$.
If $k = jq$, Lucas' theorem gives $\binom{dq}{jq} \equiv \binom{d}{j} \pmod q$, and
$q \nmid \binom{d}{j}$ because $q > d$, so $\gcd(dq, \binom{dq}{jq}) = \gcd(d, \binom{dq}{jq})$.
The identity appears in the proof of [CuYa26, Lemma 2.1] and the congruence in the proof of
[CuYa26, Corollary 6.3]. For $d$ prime the formula says $f(pq) = p$ (Erdős and Szekeres), which
formal-conjectures proves as `erdos_700.variants.prime_mul` from the same two facts (deriving
the first from Lucas' theorem). Neither of those states the formula for composite $d$; it
appears, with essentially the same argument (using Lucas' congruence also for the indices
$q \nmid k$), in the proof of Theorem 1 of [Agu26] (J. Agustin, Zenodo,
[doi:10.5281/zenodo.25118987](https://doi.org/10.5281/zenodo.25118987), 2026).

The hypothesis $q > d$ is needed: $f(24) = 3$, but the right-hand side for $d = 8$, $q = 3$
is $4$. -/
theorem erdos_700.variants.mul_prime_reduction (d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime)
    (hdq : d < q) :
    f (d * q) = sInf {m | ∃ j, 1 ≤ j ∧ j ≤ d / 2 ∧ m = Nat.gcd d ((d * q).choose (j * q))} := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.mul_prime_reduction d q hd hq hdq

/-- $f(4q) = 4$ for every prime $q > 4$. Since $P(4q) = q$, every such $4q$ satisfies
$f(n) = n/P(n)$. This is also proved in [Agu26] (remark on trivial cofactors). -/
theorem erdos_700.variants.four_mul_prime (q : ℕ) (hq : q.Prime) (hq4 : 4 < q) :
    f (4 * q) = 4 := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.four_mul_prime q hq hq4

/-- Let $q > 8$ be prime. Then $f(8q) \in \{4, 8\}$. Here $8q/P(8q) = 8$, so $8q$ satisfies
$f(n) = n/P(n)$ if and only if $f(8q) = 8$. Proof idea: Kummer's theorem counts carries in
base $2$. -/
theorem erdos_700.variants.eight_mul_prime (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    f (8 * q) = 4 ∨ f (8 * q) = 8 := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.eight_mul_prime q hq h8

/-- Let $q > 8$ be prime. Then $f(8q) = 4$ if and only if $q = 2^j + 1$ or $3q = 2^j + 1$ for
some $j$. Together with the previous theorem, this decides whether $8q$ satisfies
$f(n) = n/P(n)$. -/
theorem erdos_700.variants.eight_mul_prime_eq_four_iff (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    f (8 * q) = 4 ↔ (∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1) := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.eight_mul_prime_eq_four_iff q hq h8

/-- Let $q > 9$ be prime. Then $f(9q) \in \{3, 9\}$. Here $9q/P(9q) = 9$, so $9q$ satisfies
$f(n) = n/P(n)$ if and only if $f(9q) = 9$. Proof idea: Kummer's theorem counts carries in
base $3$. -/
theorem erdos_700.variants.nine_mul_prime (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    f (9 * q) = 3 ∨ f (9 * q) = 9 := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.nine_mul_prime q hq h9

/-- Let $q > 9$ be prime. Then $f(9q) = 3$ if and only if $2q = 3^i + 1$ for some $i$. Together
with the previous theorem, this decides whether $9q$ satisfies $f(n) = n/P(n)$. -/
theorem erdos_700.variants.nine_mul_prime_eq_three_iff (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    f (9 * q) = 3 ↔ ∃ i : ℕ, 2 * q = 3 ^ i + 1 := by
  exact Mathlab.Erdos700.Upstream.erdos_700.variants.nine_mul_prime_eq_three_iff q hq h9

end Erdos700
