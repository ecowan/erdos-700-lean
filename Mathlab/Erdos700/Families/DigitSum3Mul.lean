module

public import Mathlib

@[expose] public section

/-!
# Base-3 digit sum is invariant under multiplication by 3

Tool (T3) of `research/erdos-700-reprove-9q/reprove.md`; used in the `j = 3` bullet of
`targets/erdos/700-families/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `s₃(3m) = s₃(m)` for the base-3 digit sum.

Proof sketch (same as `digits_two_sum_two_mul` in `EightQ/DigitSumDouble.lean`): `m = 0` is
`simp`. Otherwise
`Nat.digits_base_mul : 1 < b → 0 < m → b.digits (b * m) = 0 :: b.digits m`, then `simp`. -/
theorem digits_three_sum_three_mul (m : ℕ) :
    (Nat.digits 3 (3 * m)).sum = (Nat.digits 3 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_base_mul (by norm_num) hm]
    simp

end Mathlab.Erdos700
