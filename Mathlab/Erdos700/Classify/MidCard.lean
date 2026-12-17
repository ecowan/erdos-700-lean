module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# The two-letter family: size

Step PB1 of `targets/erdos/700-classify/TARGET.md` (P2 Theorem 2 (ii), two-letter corollary).
-/

namespace Mathlab.Erdos700

/-- `midFamily l (k+1)` has exactly `2^k` elements (for `l ≥ 5`; `l ≥ 3` would do).

Proof sketch: `Finset.card_image_of_injOn`, `Finset.card_powerset`, `Nat.card_Ico`. Injectivity
of `midNum l (k+1)` on subsets of `Ico 1 (k+1)`: the summands are digits `< l`
(`(l-1)/2 + 1 < l`), so digit `i` of `midNum l (k+1) U` is recovered as
`midNum l (k+1) U / l ^ i % l` (split the sum at `i` with `Finset.sum_range_succ` /
`Finset.range_eq_Ico` / `Finset.sum_Ico_consecutive`, or go through
`Nat.ofDigits` and `Nat.ofDigits_inj_of_len_eq` with `Nat.ofDigits_eq_sum_mapIdx`), and for
`1 ≤ i ≤ k` that digit tells whether `i ∈ U`. -/
theorem midFamily_card {l : ℕ} (hl : 5 ≤ l) (k : ℕ) : (midFamily l (k + 1)).card = 2 ^ k := by
  have hl1 : 1 < l := by omega
  have key : ∀ (f : ℕ → ℕ) (n : ℕ), Nat.ofDigits l ((List.range n).map f) = ∑ i ∈ Finset.range n, f i * l ^ i := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
      simp [mul_comm]
  rw [midFamily, Finset.card_image_of_injOn, Finset.card_powerset, Nat.card_Ico]
  · simp
  · intro U hU V hV h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hU hV
    have hlt : ∀ (W : Finset ℕ) (i : ℕ), ((l - 1) / 2 + if i = 0 ∨ i ∈ W then 1 else 0) < l := by
      intro W i; split_ifs <;> omega
    have hL := Nat.ofDigits_inj_of_len_eq hl1 (L1 := (List.range (k+1)).map fun i => ((l - 1) / 2 + if i = 0 ∨ i ∈ U then 1 else 0))
      (L2 := (List.range (k+1)).map fun i => ((l - 1) / 2 + if i = 0 ∨ i ∈ V then 1 else 0)) (by simp)
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hlt U i)
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hlt V i)
      (by rw [key, key]; exact h)
    ext i
    constructor
    · intro hi
      have hik : i ∈ Finset.Ico 1 (k+1) := hU hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hik).1
      have := congrArg (fun L => L[i]?) hL
      simp [(Finset.mem_Ico.1 hik).2] at this
      have h2 : i ≠ 0 := by omega
      by_contra hn
      simp [h2, hi, hn] at this
    · intro hi
      have hik : i ∈ Finset.Ico 1 (k+1) := hV hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hik).1
      have := congrArg (fun L => L[i]?) hL
      simp [(Finset.mem_Ico.1 hik).2] at this
      have h2 : i ≠ 0 := by omega
      by_contra hn
      simp [h2, hi, hn] at this

end Mathlab.Erdos700
