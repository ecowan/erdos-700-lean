module

public import Mathlib
public import Mathlab.Erdos700.EightQ.Values

@[expose] public section

/-!
# Erdős Problem 700 (a), partial: `f(4q)` and `f(8q)` for primes `q`

*Reference:* [erdosproblems.com/700](https://www.erdosproblems.com/700)

Erdős and Szekeres [ErSz78] define `f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))` and ask for a
characterisation of the composite `n` with `f(n) = n / P(n)`, where `P(n)` is the largest
prime factor of `n` as on erdosproblems.com (the paper uses the largest prime-power divisor; for
`n = dq` with `q > d` prime both equal `q`). This file states the values of `f(4q)` and `f(8q)` for primes `q`:

* `f(4q) = 4` for every prime `q ≥ 5`;
* `f(8q) ∈ {4, 8}` for every prime `q > 8`;
* `f(8q) = 4` exactly when `q = 2^j + 1` or `3q = 2^j + 1` for some `j`.

The function `f` is written inline in each statement, exactly as in formal-conjectures
(`Erdos700.f` in `FormalConjectures/ErdosProblems/700.lean`): it is the `sInf` of a set of
natural numbers, hence `0` when the range of `k` is empty.

The two devices used to reduce to the multiples `k = jq`, the identity
`k * C(n,k) = n * C(n-1,k-1)` and the Lucas congruence `C(dq, jq) ≡ C(d, j) (mod q)`, appear in
the proofs of Cui–Yang, arXiv:2611.25794, Lemma 2.1 and Corollary 6.3; the reduction of `f(dq)`
itself is not stated there.

*References:*
 * [ErSz78] Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
   coefficients_, Austral. Math. Soc. Gaz. (1978), 97-99.
 * Cui and Yang, arXiv:2611.25794 (2026), Lemma 2.1 and the proof of Cor. 6.3.
-/

namespace Mathlab.Erdos700

/-- `f(4q) = 4` for every prime `q ≥ 5`, where
`f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem four_mul_prime (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 4 * q / 2 ∧
      m = Nat.gcd (4 * q) ((4 * q).choose k)} = 4 := by
  refine sInf_eq_of_mem_of_le ⟨q, by omega, by omega, (gcd_four_one hq h5).symm⟩ ?_
  rintro x ⟨k, hk1, hk2, rfl⟩
  exact four_le_gcd_four hq h5 hk1 hk2

/-- `f(8q) = 4` or `f(8q) = 8` for every prime `q > 8`, where
`f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem eight_mul_prime_eq (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 8 * q / 2 ∧
      m = Nat.gcd (8 * q) ((8 * q).choose k)} = 4 ∨
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 8 * q / 2 ∧
      m = Nat.gcd (8 * q) ((8 * q).choose k)} = 8 := by
  by_cases hf : (∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1)
  · exact Or.inl ((sInf_eight_eq_four_iff hq h8).2 hf)
  · exact Or.inr (sInf_eight_eq_eight_of_not hq h8 hf)

/-- For a prime `q > 8`, `f(8q) = 4` if and only if `q = 2^j + 1` for some `j` or
`3q = 2^j + 1` for some `j`, where `f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem eight_mul_prime_eq_four_iff (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 8 * q / 2 ∧
      m = Nat.gcd (8 * q) ((8 * q).choose k)} = 4 ↔
    (∃ j : ℕ, q = 2 ^ j + 1) ∨
    (∃ j : ℕ, 3 * q = 2 ^ j + 1) := by
  exact sInf_eight_eq_four_iff hq h8

end Mathlab.Erdos700
