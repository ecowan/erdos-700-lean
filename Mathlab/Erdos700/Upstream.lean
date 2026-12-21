module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.Classify
public import Mathlab.Erdos700.Upstream.Glue
public import Mathlab.Erdos700.EightQ
public import Mathlab.Erdos700.Families

@[expose] public section

/-!
# Bridge to `FormalConjectures/ErdosProblems/700.lean`

This file is not a locked target. It restates, in the namespace `Mathlab.Erdos700.Upstream`, the
declarations proposed for `google-deepmind/formal-conjectures` in
`research/erdos-700/upstream/700.lean`, and proves each of them from the locked theorems of
`Mathlab/Erdos700/Classify.lean`, `Mathlab/Erdos700/EightQ.lean` and
`Mathlab/Erdos700/Families.lean`.

The definitions `f`, `P`, `fSet` and `L` and the twelve `erdos_700.variants.*`
signatures (and three API tests for `L`) are in
`Mathlab/Erdos700/Upstream/Defs.lean` and here. They are copied verbatim from the upstream draft,
without the `category`, `AMS` and `formal_proof` attributes (which need `FormalConjecturesUtil`).
`research/erdos-700/upstream/check_signatures.py` compares the two texts mechanically.
-/

namespace Mathlab.Erdos700.Upstream

open Finset

-- BEGIN UPSTREAM THEOREMS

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
  exact f_mul_prime_eq_sInf hd hq hdq

/-- Let $d \ge 2$ and let $q > d$ be prime. Then $f(dq) \le d$. Erdős–Szekeres [ErSz78, (7)]
state $f(n) \le n/Q(n)$ for composite $n$, where $Q(n)$ is the largest prime-power divisor of $n$; their argument proves it when $n$ is not a prime power.
Here $Q(dq) = P(dq) = q$. -/
theorem erdos_700.variants.mul_prime_le (d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) :
    f (d * q) ≤ d := by
  exact f_mul_prime_le hd hq hdq

/-- Let $d \ge 2$ and let $q > d$ be prime. Then $f(dq) < d$ if and only if $q \in L_d$.
Since $P(dq) = q$ and $f(dq) \le d$ (`erdos_700.variants.mul_prime_le`), the integer $n = dq$
satisfies $f(n) = n/P(n)$ if and only if $q \notin L_d$. The integers of this form are
exactly the composite $n$ with $P(n)^2 > n$. -/
theorem erdos_700.variants.mul_prime_lt_iff (d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime)
    (hdq : d < q) :
    f (d * q) < d ↔ q ∈ L d := by
  exact f_mul_prime_lt_iff hd hq hdq

/-- Let $d \ge 2$. Then $L_d = \emptyset$ if and only if $d$ is prime or $d = 4$.

With `erdos_700.variants.mul_prime_lt_iff`, the case of a prime $d$ gives
`erdos_700.variants.prime_mul` again, and the case $d = 4$ gives
`erdos_700.variants.four_mul_prime`. The statement concerns all integers in $L_d$. It does not
say that $L_d$ contains a prime when $d$ is composite and $d \ne 4$. -/
theorem erdos_700.variants.L_eq_empty_iff (d : ℕ) (hd : 2 ≤ d) :
    L d = ∅ ↔ d.Prime ∨ d = 4 := by
  exact L_empty_iff d hd

/-- $f(4q) = 4$ for every prime $q > 4$. Since $P(4q) = q$, every such $4q$ satisfies
$f(n) = n/P(n)$. This is also proved in [Agu26] (remark on trivial cofactors). -/
theorem erdos_700.variants.four_mul_prime (q : ℕ) (hq : q.Prime) (hq4 : 4 < q) :
    f (4 * q) = 4 := by
  have h := f_mul_prime_le (d := 4) (by norm_num) hq hq4
  have h' := (f_mul_prime_lt_iff (d := 4) (by norm_num) hq hq4).not
  rw [L_eq, (L_empty_iff 4 (by norm_num)).2 (Or.inr rfl)] at h'
  have := h'.2 (Set.notMem_empty q)
  omega

/-- Let $q > 8$ be prime. Then $f(8q) \in \{4, 8\}$. Here $8q/P(8q) = 8$, so $8q$ satisfies
$f(n) = n/P(n)$ if and only if $f(8q) = 8$. Proof idea: Kummer's theorem counts carries in
base $2$. -/
theorem erdos_700.variants.eight_mul_prime (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    f (8 * q) = 4 ∨ f (8 * q) = 8 := by
  exact Mathlab.Erdos700.eight_mul_prime_eq q hq h8

/-- Let $q > 8$ be prime. Then $f(8q) = 4$ if and only if $q = 2^j + 1$ or $3q = 2^j + 1$ for
some $j$. Together with the previous theorem, this decides whether $8q$ satisfies
$f(n) = n/P(n)$. -/
theorem erdos_700.variants.eight_mul_prime_eq_four_iff (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    f (8 * q) = 4 ↔ (∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1) := by
  exact Mathlab.Erdos700.eight_mul_prime_eq_four_iff q hq h8

/-- Let $q > 9$ be prime. Then $f(9q) \in \{3, 9\}$. Here $9q/P(9q) = 9$, so $9q$ satisfies
$f(n) = n/P(n)$ if and only if $f(9q) = 9$. Proof idea: Kummer's theorem counts carries in
base $3$. -/
theorem erdos_700.variants.nine_mul_prime (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    f (9 * q) = 3 ∨ f (9 * q) = 9 := by
  exact Mathlab.Erdos700.nine_mul_prime_eq q hq h9

/-- Let $q > 9$ be prime. Then $f(9q) = 3$ if and only if $2q = 3^i + 1$ for some $i$. Together
with the previous theorem, this decides whether $9q$ satisfies $f(n) = n/P(n)$. -/
theorem erdos_700.variants.nine_mul_prime_eq_three_iff (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    f (9 * q) = 3 ↔ ∃ i : ℕ, 2 * q = 3 ^ i + 1 := by
  exact Mathlab.Erdos700.nine_mul_prime_eq_three_iff q hq h9

/-- $L_8$ is the set of the integers $2^i + 1$ with $i \ge 3$ and $(2^i + 1)/3$ with $i \ge 5$
odd. So $L_8$ has $O(\log x)$ elements up to $x$, and a prime $q > 8$ has $f(8q) < 8$ if and only
if $q = 2^i + 1$ or $3q = 2^i + 1$ for some $i$.

One digit fact behind this is a comment in the OEIS: the $m$ with $\binom{4m-1}{m}$ odd are the
$2^n (2^{2k+1} + 1)/3$ ([A263132](https://oeis.org/A263132)). The two families are
[A000051](https://oeis.org/A000051) and [A007583](https://oeis.org/A007583). -/
theorem erdos_700.variants.L_eight :
    L 8 = {m | ∃ i, 3 ≤ i ∧ m = 2 ^ i + 1} ∪ {m | ∃ i, 5 ≤ i ∧ Odd i ∧ 3 * m = 2 ^ i + 1} := by
  exact Mathlab.Erdos700.L_eight

/-- $L_9$ is the set of the integers $(3^i + 1)/2$ with $i \ge 3$. So $L_9$ has $O(\log x)$
elements up to $x$, and a prime $q > 9$ has $f(9q) < 9$ if and only if $2q = 3^i + 1$ for some
$i$.

The digit fact behind this is recorded in the OEIS: see [A073216](https://oeis.org/A073216) for
the $n$ with $3$ the exact power of $3$ dividing $\binom{3n}{n}$, and
[A007051](https://oeis.org/A007051) for the family. -/
theorem erdos_700.variants.L_nine :
    L 9 = {m | ∃ i, 3 ≤ i ∧ 2 * m = 3 ^ i + 1} := by
  exact Mathlab.Erdos700.L_nine

/-- Let $d \ge 2$ be composite with $d \notin \{4, 8, 9\}$. Then there are $c > 0$ and $x_0$ such
that $\#(L_d \cap [1, x]) \ge x^c$ for all $x \ge x_0$.

So $L_d$ is empty for $d = 4$, has logarithmic size for $d \in \{8, 9\}$, and has at least
polynomial size for every other composite $d$. The statement counts integers. It does not say
that $L_d$ contains a prime. -/
theorem erdos_700.variants.L_polynomial_growth (d : ℕ) (hd : 2 ≤ d) (hp : ¬ d.Prime)
    (h4 : d ≠ 4) (h8 : d ≠ 8) (h9 : d ≠ 9) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, (x : ℝ) ^ c ≤ ((L d ∩ Set.Icc 1 x).ncard : ℝ) := by
  classical
  obtain ⟨c, hc, x₀, h⟩ := L_poly d hd hp (by simp [h4, h8, h9])
  refine ⟨c, hc, x₀, fun x hx => ?_⟩
  rw [ncard_L_inter_Icc]
  exact h x hx

-- END UPSTREAM THEOREMS

-- BEGIN UPSTREAM TESTS

/-- `9` is in $L_8$: $v_2\binom{72}{36} = 2 < 3 = v_2(8)$. -/
theorem nine_mem_L_eight : 9 ∈ L 8 := by
  refine ⟨by norm_num, by norm_num, 2, by norm_num, by norm_num, 4, by norm_num, by norm_num, ?_⟩
  have h : (8 * 9).choose (4 * 9) = 2 ^ 2 * 110628135069209194801 := by
    rw [show 8 * 9 = 72 from rfl, show 4 * 9 = 36 from rfl]; decide +kernel
  have h8 : padicValNat 2 8 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl]; exact pv_prime_pow 3
  have hodd : padicValNat 2 110628135069209194801 = 0 :=
    pv_eq_zero_of_not_dvd (by norm_num)
  rw [h, h8, pv_mul (by norm_num) (by norm_num), hodd, pv_prime_pow]
  norm_num

/-- `1` is not in $L_4$, since $1 \not> 4$. -/
theorem one_notMem_L_four : 1 ∉ L 4 := fun h => absurd h.1 (by norm_num)

/-- `8` is not in $L_4$, since $\gcd(8, 4) \ne 1$. -/
theorem eight_notMem_L_four : 8 ∉ L 4 := fun h => by
  have := h.2.1
  norm_num at this

-- END UPSTREAM TESTS

end Mathlab.Erdos700.Upstream
