module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# Block families: injectivity

Step PC1 of `targets/erdos/700-classify/TARGET.md` (P3 Theorems 4.4, 4.5, "Injectivity").
-/

namespace Mathlab.Erdos700

private lemma bc_ne {b : ℕ} (a0 b0 : ℕ) (ha : a0 < b) (hb : b0 < b) (hab : a0 ≠ b0)
    (H P Q : List ℕ) (hP : P = a0 :: P.tail) (hQ : Q = b0 :: Q.tail) :
    Nat.ofDigits b (H ++ P) ≠ Nat.ofDigits b (H ++ Q) := by
  intro h
  rw [Nat.ofDigits_append, Nat.ofDigits_append] at h
  have h2 := Nat.add_left_cancel h
  have hb0 : 0 < b := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left (pow_pos hb0 _) h2
  rw [hP, hQ, Nat.ofDigits_cons, Nat.ofDigits_cons] at h3
  have := congrArg (· % b) h3
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

private lemma bc_cons (b : ℕ) (H A B : List ℕ) (x : Bool) (ω : List Bool) :
    blockNum b H A B (x :: ω) = blockNum b (H ++ if x then B else A) A B ω := by
  cases x <;> simp [blockNum, List.flatMap_cons]

private lemma bc_inj {b : ℕ} (A B : List ℕ) (a0 b0 : ℕ) (A' B' : List ℕ)
    (hA : A = a0 :: A') (hB : B = b0 :: B') (hab : a0 ≠ b0) (ha : a0 < b) (hb : b0 < b) :
    ∀ (ω : List Bool) (H : List ℕ) (ω' : List Bool), ω.length = ω'.length →
      blockNum b H A B ω = blockNum b H A B ω' → ω = ω' := by
  intro ω
  induction ω with
  | nil => intro H ω' hl _; simpa using hl.symm
  | cons x ω ih =>
    intro H ω' hl h
    cases ω' with
    | nil => simp at hl
    | cons y ω1 =>
      by_cases hxy : x = y
      · subst hxy
        rw [bc_cons, bc_cons] at h
        rw [ih _ _ (by simpa using hl) h]
      · exfalso
        have key : ∀ R R' : List ℕ, Nat.ofDigits b (H ++ (a0 :: A') ++ R) ≠
            Nat.ofDigits b (H ++ (b0 :: B') ++ R') := by
          intro R R'
          rw [List.append_assoc, List.append_assoc]
          exact bc_ne a0 b0 ha hb hab H _ _ (by simp) (by simp)
        have key2 : ∀ R R' : List ℕ, Nat.ofDigits b (H ++ (b0 :: B') ++ R) ≠
            Nat.ofDigits b (H ++ (a0 :: A') ++ R') := fun R R' => (key R' R).symm
        subst hA hB
        cases x <;> cases y <;> simp at hxy <;>
          simp only [blockNum, List.flatMap_cons, List.append_assoc] at h key key2 ⊢ <;> simp at h
        · exact key _ _ (by simpa [List.append_assoc] using h)
        · exact key2 _ _ (by simpa [List.append_assoc] using h)

/-- If the two blocks start with different digits and all digits are `< b`, the `2^n` words of
length `n` give `2^n` different numbers.

Proof sketch: `Finset.card_image_of_injective` and `Fintype.card_fun`/`Fintype.card_bool`,
after showing `ω ↦ blockNum b H A B (List.ofFn ω)` is injective on `Fin n → Bool`. For lists of
digits `< b`, `(Nat.ofDigits b L / b ^ p) % b = L.getD p 0` (induction on `L`, or
`Nat.ofDigits_append` with `List.take`/`List.drop`; alternatively pad both lists with zeros to a
common length and use `Nat.ofDigits_inj_of_len_eq`). If `ω ≠ ω'`, take the least `i` with
`ω i ≠ ω' i`: the two digit lists share the prefix `H ++ (blocks < i)` of length `p`, and at
position `p` one has `a0` and the other `b0`. An induction on the word (generalising `H`) keeps
the bookkeeping small: `blockNum b H A B (x :: ω) = blockNum b (H ++ block x) A B ω`. -/
theorem blockFamily_card {b : ℕ} (hb : 2 ≤ b) (H A B : List ℕ) (a0 b0 : ℕ) (A' B' : List ℕ)
    (hA : A = a0 :: A') (hB : B = b0 :: B') (hab : a0 ≠ b0)
    (hdig : ∀ x ∈ H ++ A ++ B, x < b) (n : ℕ) :
    (blockFamily b H A B n).card = 2 ^ n := by
  have ha : a0 < b := hdig a0 (by simp [hA])
  have hb' : b0 < b := hdig b0 (by simp [hB])
  unfold blockFamily
  rw [Finset.card_image_of_injective]
  · simp
  · intro f g h
    have := bc_inj A B a0 b0 A' B' hA hB hab ha hb' _ H _ (by simp) h
    exact List.ofFn_injective this

end Mathlab.Erdos700
