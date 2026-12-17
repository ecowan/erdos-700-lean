module

public import Mathlib

@[expose] public section

/-!
# Binary digit sum is invariant under doubling

Tool (T4) of the reference argument; used in step 4 of `targets/erdos/700-8q/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `s(2m) = s(m)` for the binary digit sum.

Proof sketch: `m = 0` is `simp`. Otherwise
`Nat.digits_base_mul : 1 < b → 0 < m → b.digits (b * m) = 0 :: b.digits m`,
then `List.sum_cons`, `zero_add`. -/
theorem digits_two_sum_two_mul (m : ℕ) :
    (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_base_mul (by norm_num) hm]
    simp

end Mathlab.Erdos700
