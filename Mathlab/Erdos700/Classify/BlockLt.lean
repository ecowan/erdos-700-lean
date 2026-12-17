module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# Block families: upper bound

Step PC2 of `targets/erdos/700-classify/TARGET.md` (P3 Theorems 4.4, 4.5, "Count").
-/

namespace Mathlab.Erdos700

/-- A block number with digits `< b` is below `b ^ (number of digits)`, and the number of digits
is at most `|H| + |ω| * max |A| |B|`.

Proof sketch: `Nat.ofDigits_lt_base_pow_length : 1 < b → (∀ x ∈ l, x < b) → Nat.ofDigits b l < b ^ l.length`,
then `Nat.pow_le_pow_right` with `List.length_append` and an induction on `ω` for
`(ω.flatMap _).length ≤ ω.length * max A.length B.length` (`List.length_flatMap` or
`List.flatMap_cons`). Membership of digits: `List.mem_append`, `List.mem_flatMap`. -/
theorem blockNum_lt {b : ℕ} (hb : 2 ≤ b) (H A B : List ℕ)
    (hdig : ∀ x ∈ H ++ A ++ B, x < b) (ω : List Bool) :
    blockNum b H A B ω < b ^ (H.length + ω.length * max A.length B.length) := by
  have hlen : (ω.flatMap fun x => bif x then B else A).length ≤ ω.length * max A.length B.length := by
    induction ω with
    | nil => simp
    | cons x t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : (bif x then B else A).length ≤ max A.length B.length := by
        cases x <;> simp
      nlinarith
  have hd : ∀ y ∈ H ++ ω.flatMap (fun x => bif x then B else A), y < b := by
    intro y hy
    simp only [List.mem_append, List.mem_flatMap] at hy
    apply hdig
    rcases hy with h | ⟨x, _, hx⟩
    · simp [h]
    · cases x <;> simp_all
  unfold blockNum
  calc _ < b ^ (H ++ ω.flatMap fun x => bif x then B else A).length :=
        Nat.ofDigits_lt_base_pow_length (by omega) hd
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [List.length_append]; omega)

end Mathlab.Erdos700
