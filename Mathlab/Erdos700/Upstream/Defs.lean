module

public import Mathlib

@[expose] public section

/-!
# Definitions copied from `FormalConjectures/ErdosProblems/700.lean`

`f`, `P` and `fSet` are upstream's definitions (commit `c115082`). `L` is the definition proposed
in `research/erdos-700/upstream/700.lean`. The bodies and docstrings are verbatim; the
`category`/`AMS` attributes on the three API lemmas are dropped.
-/

namespace Mathlab.Erdos700.Upstream

open Finset

-- BEGIN UPSTREAM DEFS

/-- `f n = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. (The infimum is `0` when the range is empty, i.e.
`n < 4`.) -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- `P n` is the largest prime factor of `n` (and `0` if `n ≤ 1`). -/
noncomputable def P (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The set whose infimum defines `f`. -/
def fSet (n : ℕ) : Set ℕ := {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

-- END UPSTREAM DEFS

-- BEGIN UPSTREAM L

/-- $L_d$ is the set of integers $m > d$ with $\gcd(m, d) = 1$ such that
$v_l\binom{dm}{jm} < v_l(d)$ for some prime $l \mid d$ and some $1 \le j < d$. Here $v_l$ is the
$l$-adic valuation.

By Kummer's theorem, $v_l\binom{dm}{jm}$ is the number of carries when $jm$ and $(d - j)m$ are
added in base $l$. So membership in $L_d$ is a condition on the digits of $m$ in the bases
$l \mid d$: for some $l$ and $j$, the addition has fewer than $v_l(d)$ carries.

Both side conditions matter. Without $m > d$, the integer $m = 1$ would belong to $L_4$.
Without $\gcd(m, d) = 1$, the integer $m = 8$ would belong to $L_4$. `L d` is empty for
`d ≤ 1`. -/
def L (d : ℕ) : Set ℕ :=
  {m | d < m ∧ m.Coprime d ∧ ∃ l, l.Prime ∧ l ∣ d ∧ ∃ j, 1 ≤ j ∧ j < d ∧
    padicValNat l ((d * m).choose (j * m)) < padicValNat l d}

-- END UPSTREAM L

end Mathlab.Erdos700.Upstream
