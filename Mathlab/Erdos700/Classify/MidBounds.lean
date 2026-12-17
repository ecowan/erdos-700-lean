module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# The two-letter family: size of the members, and `l ∤ m`

Step PB2 of `targets/erdos/700-classify/TARGET.md` (P2 Lemma 1 (1)).
-/

namespace Mathlab.Erdos700

/-- A member `m` of `midFamily l (k+1)`, `l ≥ 5`, satisfies `2 l^k ≤ m < l^(k+1)` and `l ∤ m`.

Proof sketch: `obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hm`, `unfold midNum`.
Upper bound: each coefficient is `≤ l - 1`, and `∑ i ∈ range (k+1), (l - 1) * l ^ i = l ^ (k+1) - 1`
(`Nat.geomSum_eq`, or induction with `Finset.sum_range_succ`).
Lower bound: the `i = k` term alone is `≥ (l-1)/2 * l^k ≥ 2 * l^k` (`Finset.single_le_sum`).
Non-divisibility: `Finset.sum_range_succ'` isolates the `i = 0` term `(l-1)/2 + 1 ∈ [1, l-1]`;
all other terms are multiples of `l` (`Finset.dvd_sum`, `pow_succ`). -/
theorem midFamily_bounds {l : ℕ} (hl : 5 ≤ l) {k m : ℕ} (hm : m ∈ midFamily l (k + 1)) :
    2 * l ^ k ≤ m ∧ m < l ^ (k + 1) ∧ ¬ l ∣ m := by
  obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hm
  unfold midNum
  have hc : 2 ≤ (l - 1) / 2 := by omega
  have hc2 : (l - 1) / 2 + 1 ≤ l - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * l ^ k ≤ ((l - 1) / 2 + if k = 0 ∨ k ∈ U then 1 else 0) * l ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ((l - 1) / 2 +
            if i = 0 ∨ i ∈ U then 1 else 0) * l ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.self_mem_range_succ k)
  · have h1 : ∀ n, ∑ i ∈ Finset.range n, (l - 1) * l ^ i + 1 = l ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have : (l - 1) * l ^ n + l ^ n = l ^ n * l := by
          obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
          simp; ring
        omega
    have h2 : ∑ i ∈ Finset.range (k + 1), ((l - 1) / 2 + if i = 0 ∨ i ∈ U then 1 else 0) * l ^ i
        ≤ ∑ i ∈ Finset.range (k + 1), (l - 1) * l ^ i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by split_ifs <;> omega)
    have := h1 (k + 1)
    omega
  · rw [Finset.sum_range_succ']
    intro h
    have h3 : l ∣ ∑ i ∈ Finset.range k, ((l - 1) / 2 +
        if i + 1 = 0 ∨ i + 1 ∈ U then 1 else 0) * l ^ (i + 1) :=
      Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_pow_self l (by omega)) _
    have h4 := (Nat.dvd_add_right h3).1 h
    simp only [true_or, ite_true, pow_zero, mul_one] at h4
    have := Nat.le_of_dvd (by omega) h4
    omega

end Mathlab.Erdos700
