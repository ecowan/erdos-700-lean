module

public import Mathlib

@[expose] public section

/-!
# Fermat bridge: a prime `2^j + 1` with `j ≠ 0` has `j` a power of two

Statement 1 of `targets/erdos/700-families/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- If `2^j + 1` is prime and `j ≠ 0` then `j = 2^r`.

Proof sketch: one line from Mathlib (`Mathlib/NumberTheory/Fermat.lean`):
`Nat.pow_of_pow_add_prime {a n : ℕ} (ha : 1 < a) (hn : n ≠ 0) (hP : (a ^ n + 1).Prime) :
∃ m : ℕ, n = 2 ^ m`, i.e. `Nat.pow_of_pow_add_prime one_lt_two hj hq`. -/
theorem exists_eq_two_pow_of_prime_two_pow_add_one {j : ℕ} (hj : j ≠ 0)
    (hq : (2 ^ j + 1).Prime) : ∃ r : ℕ, j = 2 ^ r := by
  exact Nat.pow_of_pow_add_prime one_lt_two hj hq

end Mathlab.Erdos700
