module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# Block families: lower bound

Step PC3 of `targets/erdos/700-classify/TARGET.md` (P3 Corollary 5.3: members are `> l^a`).
-/

namespace Mathlab.Erdos700

/-- If the head is nonempty and each block has a nonzero digit, a word of length `n ≥ 1` gives a
number `≥ b^n`.

Proof sketch: the last block starts at position `p ≥ |H| + (n - 1) ≥ n` (every block is
nonempty) and has a nonzero digit at some position `p' ≥ p`. For any list,
`x ∈ L` at index `i` with `x ≠ 0` gives `b ^ i ≤ Nat.ofDigits b L` (induction on `L` with
`Nat.ofDigits_cons`, or `Nat.ofDigits_append` splitting at `i`). Induction on `ω` from the
right (`List.reverseRec`) or generalising `H` (`blockNum b H A B (x :: ω) =
blockNum b (H ++ block x) A B ω`) both work. -/
theorem pow_length_le_blockNum {b : ℕ} (hb : 2 ≤ b) (H A B : List ℕ) (hH : H ≠ [])
    (hA : ∃ x ∈ A, x ≠ 0) (hB : ∃ x ∈ B, x ≠ 0) (ω : List Bool) (hω : ω ≠ []) :
    b ^ ω.length ≤ blockNum b H A B ω := by
  have key : ∀ (P S : List ℕ) (x : ℕ), x ≠ 0 → b ^ P.length ≤ Nat.ofDigits b (P ++ x :: S) := by
    intro P S x hx
    rw [Nat.ofDigits_append, Nat.ofDigits_cons]
    have : 1 ≤ x + b * Nat.ofDigits b S := by omega
    calc b ^ P.length = b ^ P.length * 1 := by ring
      _ ≤ b ^ P.length * (x + b * Nat.ofDigits b S) := Nat.mul_le_mul_left _ this
      _ ≤ _ := Nat.le_add_left _ _
  have blk : ∀ (H C : List ℕ), (∃ x ∈ C, x ≠ 0) →
      b ^ H.length ≤ Nat.ofDigits b (H ++ C) ∧ 1 ≤ C.length := by
    intro H C ⟨x, hx, hx0⟩
    obtain ⟨P, S, rfl⟩ := List.append_of_mem hx
    refine ⟨?_, by simp; omega⟩
    have := key (H ++ P) S x hx0
    rw [← List.append_assoc]
    refine le_trans (Nat.pow_le_pow_right (by omega) (by simp)) this
  have main : ∀ (ω : List Bool) (H : List ℕ), ω ≠ [] →
      b ^ (H.length + ω.length - 1) ≤ blockNum b H A B ω := by
    intro ω
    induction ω with
    | nil => intro H h; exact absurd rfl h
    | cons x t ih =>
      intro H _
      cases t with
      | nil =>
        have hC : ∃ y ∈ (bif x then B else A), y ≠ 0 := by cases x <;> simpa
        have := (blk H _ hC).1
        simpa [blockNum] using this
      | cons y t' =>
        have hC : ∃ y ∈ (bif x then B else A), y ≠ 0 := by cases x <;> simpa
        have h1 := (blk H _ hC).2
        have := ih (H ++ (bif x then B else A)) (by simp)
        have e : blockNum b H A B (x :: y :: t') =
            blockNum b (H ++ (bif x then B else A)) A B (y :: t') := by
          simp [blockNum, List.append_assoc]
        rw [e]
        refine le_trans (Nat.pow_le_pow_right (by omega) ?_) this
        simp only [List.length_append, List.length_cons] at *
        omega
  have := main ω H hω
  have h1 : 1 ≤ H.length := List.length_pos_iff.mpr hH
  exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) this

end Mathlab.Erdos700
