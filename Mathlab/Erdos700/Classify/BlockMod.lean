module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# Block families: the lowest digit

Step PC4 of `targets/erdos/700-classify/TARGET.md` (P3 Theorems 4.4, 4.5: "the lowest digit of
`m` is 1").
-/

namespace Mathlab.Erdos700

/-- The residue of a block number mod `b` is its lowest digit.

Proof sketch: `unfold blockNum`, `List.cons_append`, `Nat.ofDigits_cons`, `Nat.add_mul_mod_self_left`. -/
theorem blockNum_mod (b h : ℕ) (H' A B : List ℕ) (ω : List Bool) :
    blockNum b (h :: H') A B ω % b = h % b := by
  unfold blockNum
  rw [List.cons_append, Nat.ofDigits_cons, Nat.add_mul_mod_self_left]

end Mathlab.Erdos700
