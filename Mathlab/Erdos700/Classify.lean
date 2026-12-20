module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Glue

@[expose] public section

/-!
# Erdős Problem 700 (a): the sets `L_d` governing `f(dq)` for primes `q > d`

*Reference:* [erdosproblems.com/700](https://www.erdosproblems.com/700)

Erdős and Szekeres [ErSz78] define `f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))` and ask for a
characterisation of the composite `n` with `f(n) = n / P(n)`, where `P(n)` is the largest
prime factor of `n` as on erdosproblems.com (the paper uses the largest prime-power divisor; for
`n = dq` with `q > d` prime both equal `q`). For `n = dq` with `q > d` prime, `f(dq) = min_{1 ≤ j ≤ d/2} gcd(d, C(dq, jq))`
(`reduction_general`), so `f(dq) < d` exactly when some prime `l ∣ d` and some `j` have
`v_l(C(dq, jq)) < v_l(d)`. The set `L d` (defined in `Mathlab/Erdos700/Classify/Defs.lean`,
unfolded by `mem_L_iff` below) collects the integers `m > d` coprime to `d` with that property:

  `m ∈ L d ↔ d < m ∧ m.Coprime d ∧ ∃ l prime, l ∣ d ∧ ∃ 1 ≤ j < d, v_l(C(dm, jm)) < v_l(d)`.

This file states:

* `reduction_general`: the reduction of `f(dq)` to the multiples `k = jq`;
* `L_empty_iff`: for `d ≥ 2`, `L d = ∅` exactly when `d` is prime or `d = 4`;
* `L_eight`, `L_nine`: `L 8` and `L 9` in closed form (both of logarithmic size);
* `L_poly`: for every other composite `d`, `#(L d ∩ [1, x]) ≥ x^c` for some `c > 0` and all
  large `x`.

The function `f` is written inline, exactly as in `Mathlab/Erdos700/EightQ.lean`. Nothing here
is about the primes in `L d`.

*References:*
 * [ErSz78] Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
   coefficients_, Austral. Math. Soc. Gaz. (1978), 97-99.
 * Cui and Yang, arXiv:2611.25794 (2026), Lemma 2.1.
-/

namespace Mathlab.Erdos700

/-- The definition of `L d`, unfolded. -/
theorem mem_L_iff (d m : ℕ) :
    m ∈ Mathlab.Erdos700.L d ↔
      d < m ∧ Nat.Coprime m d ∧ ∃ l, l.Prime ∧ l ∣ d ∧ ∃ j, 1 ≤ j ∧ j < d ∧
        padicValNat l (Nat.choose (d * m) (j * m)) < padicValNat l d := by
  exact Iff.rfl

/-- For `d ≥ 2` and a prime `q > d`, `f(dq) = min_{1 ≤ j ≤ d/2} gcd(d, C(dq, jq))`, where
`f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem reduction_general (d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ d * q / 2 ∧
      m = Nat.gcd (d * q) ((d * q).choose k)} =
    (Finset.Icc 1 (d / 2)).inf'
      (Finset.nonempty_Icc.2 (Nat.div_pos hd (by norm_num)))
      (fun j => Nat.gcd d ((d * q).choose (j * q))) := by
  exact sInf_mul_prime_eq_inf' hd hq hdq _

/-- For `d ≥ 2`, `L d` is empty if and only if `d` is prime or `d = 4`. -/
theorem L_empty_iff (d : ℕ) (hd : 2 ≤ d) :
    Mathlab.Erdos700.L d = ∅ ↔ d.Prime ∨ d = 4 := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    exact (L_nonempty_of_composite hd hcon.1 hcon.2).ne_empty h
  · rintro (hp | rfl)
    · exact L_prime_eq_empty hp
    · exact L_four_eq_empty

/-- `L 8` consists of the numbers `2^i + 1` with `i ≥ 3` and `(2^i + 1) / 3` with `i ≥ 5` odd. -/
theorem L_eight :
    Mathlab.Erdos700.L 8 =
      {m : ℕ | ∃ i, 3 ≤ i ∧ m = 2 ^ i + 1} ∪
      {m : ℕ | ∃ i, 5 ≤ i ∧ Odd i ∧ 3 * m = 2 ^ i + 1} := by
  exact L_eight_eq

/-- `L 9` consists of the numbers `(3^i + 1) / 2` with `i ≥ 3`. -/
theorem L_nine :
    Mathlab.Erdos700.L 9 = {m : ℕ | ∃ i, 3 ≤ i ∧ 2 * m = 3 ^ i + 1} := by
  exact L_nine_eq

/-- For composite `d ∉ {4, 8, 9}` there is `c > 0` with `#(L d ∩ [1, x]) ≥ x^c` for all large
`x`. The count does not depend on the decidability instance. -/
theorem L_poly (d : ℕ) [DecidablePred (· ∈ Mathlab.Erdos700.L d)] (hd : 2 ≤ d)
    (hp : ¬ d.Prime) (h489 : d ∉ ({4, 8, 9} : Finset ℕ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ c ≤ (((Finset.Icc 1 x).filter (· ∈ Mathlab.Erdos700.L d)).card : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h489
  exact L_poly_of_composite hd hp h489.1 h489.2.1 h489.2.2

end Mathlab.Erdos700
