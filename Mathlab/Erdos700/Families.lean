module

public import Mathlib
public import Mathlab.Erdos700.EightQ
public import Mathlab.Erdos700.Families.FermatBridge
public import Mathlab.Erdos700.Families.WagstaffBridge
public import Mathlab.Erdos700.Families.Values

@[expose] public section

/-!
# Erdős Problem 700 (a), partial: named families for `f(8q)`, and `f(9q)`, for primes `q`

*Reference:* [erdosproblems.com/700](https://www.erdosproblems.com/700)

Erdős and Szekeres [ErSz78] define `f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))` and ask for a
characterisation of the composite `n` with `f(n) = n / P(n)`, where `P(n)` is the largest
prime factor of `n` as on erdosproblems.com (the paper uses the largest prime-power divisor; for
`n = dq` with `q > d` prime both equal `q`). This file states:

* a prime of the form `2^j + 1` with `j ≠ 0` has `j` a power of two (Fermat primes);
* a prime `q > 3` with `3q = 2^j + 1` has `j` prime (Wagstaff primes);
* `f(8q) = 4` for a prime `q > 8` exactly when `q` is a Fermat prime or a Wagstaff prime;
* `f(9q) ∈ {3, 9}` for every prime `q > 9`;
* `f(9q) = 3` exactly when `2q = 3^i + 1` for some `i`.

The function `f` is written inline in each statement, exactly as in formal-conjectures
(`Erdos700.f` in `FormalConjectures/ErdosProblems/700.lean`): it is the `sInf` of a set of
natural numbers, hence `0` when the range of `k` is empty.

*References:*
 * [ErSz78] Erdős, P. and Szekeres, G., _Some number theoretic problems on binomial
   coefficients_, Austral. Math. Soc. Gaz. (1978), 97-99.
 * Cui and Yang, arXiv:2611.25794 (2026), Lemma 2.1 and the proof of Cor. 6.3.
-/

namespace Mathlab.Erdos700

/-- If `q = 2^j + 1` is prime and `j ≠ 0` then `j` is a power of two. -/
theorem fermat_of_two_pow_add_one (q j : ℕ) (hq : q.Prime) (hj : j ≠ 0)
    (h : q = 2 ^ j + 1) : ∃ r : ℕ, j = 2 ^ r := by
  subst h
  exact exists_eq_two_pow_of_prime_two_pow_add_one hj hq

/-- If `q > 3` is prime and `3q = 2^j + 1` then `j` is prime. -/
theorem wagstaff_of_three_mul (q j : ℕ) (hq : q.Prime) (h3 : 3 < q)
    (h : 3 * q = 2 ^ j + 1) : j.Prime := by
  exact prime_of_three_mul_prime_eq_two_pow_add_one hq h3 h

/-- For a prime `q > 8`, `f(8q) = 4` if and only if `q = 2^(2^r) + 1` is a Fermat prime or
`q = (2^p + 1) / 3` is a Wagstaff prime, where `f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem eight_mul_prime_eq_four_iff_fermat_or_wagstaff (q : ℕ) (hq : q.Prime) (h8 : 8 < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 8 * q / 2 ∧
      m = Nat.gcd (8 * q) ((8 * q).choose k)} = 4 ↔
    (∃ r : ℕ, q = 2 ^ (2 ^ r) + 1) ∨
    (∃ p : ℕ, p.Prime ∧ 3 * q = 2 ^ p + 1) := by
  rw [eight_mul_prime_eq_four_iff q hq h8]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · have hj0 : j ≠ 0 := by
        rintro rfl
        simp at hj
        omega
      obtain ⟨r, rfl⟩ := fermat_of_two_pow_add_one q j hq hj0 hj
      exact Or.inl ⟨r, hj⟩
    · exact Or.inr ⟨j, wagstaff_of_three_mul q j hq (by omega) hj, hj⟩
  · rintro (⟨r, hr⟩ | ⟨p, -, hp⟩)
    · exact Or.inl ⟨2 ^ r, hr⟩
    · exact Or.inr ⟨p, hp⟩

/-- `f(9q) = 3` or `f(9q) = 9` for every prime `q > 9`, where
`f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem nine_mul_prime_eq (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 9 * q / 2 ∧
      m = Nat.gcd (9 * q) ((9 * q).choose k)} = 3 ∨
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 9 * q / 2 ∧
      m = Nat.gcd (9 * q) ((9 * q).choose k)} = 9 := by
  by_cases hf : ∃ i : ℕ, 2 * q = 3 ^ i + 1
  · exact Or.inl ((sInf_nine_eq_three_iff hq h9).2 hf)
  · exact Or.inr (sInf_nine_eq_nine_of_not hq h9 hf)

/-- For a prime `q > 9`, `f(9q) = 3` if and only if `2q = 3^i + 1` for some `i`, where
`f(n) = min_{1 < k ≤ n/2} gcd(n, C(n,k))`. -/
theorem nine_mul_prime_eq_three_iff (q : ℕ) (hq : q.Prime) (h9 : 9 < q) :
    sInf {m : ℕ | ∃ k,
      1 < k ∧
      k ≤ 9 * q / 2 ∧
      m = Nat.gcd (9 * q) ((9 * q).choose k)} = 3 ↔
    ∃ i : ℕ, 2 * q = 3 ^ i + 1 := by
  exact sInf_nine_eq_three_iff hq h9

end Mathlab.Erdos700
