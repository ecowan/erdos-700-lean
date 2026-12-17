module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# `U ↦ m(U)` is injective

Step PA4 of `targets/erdos/700-classify/TARGET.md` (P1 Theorem P1 (d), injectivity).
-/

namespace Mathlab.Erdos700

/-- `sepFamily l r G n` has exactly `2^n` elements.

Proof sketch: `Finset.card_image_of_injOn`, `Finset.card_powerset`, `Finset.card_range`.
`U ↦ insert n U` is injective on subsets of `range n`. `U ↦ sepNum l r G U` is injective: the
padding `1 + ∑_{i ≤ t} l^(T i)` is `< l ^ sepB r G` (its exponents are `≤ sepB r G - G`), and
`sepS l r G U` is a multiple of `l ^ sepB r G`, so `sepNum l r G U / l ^ sepB r G =
∑ u ∈ U, (l ^ G) ^ u`, and a sum of distinct powers of a base `≥ 2` determines the exponent set
(e.g. `Nat.sum_two_pow_lt`-style induction on `max U`, or digits: `Nat.ofDigits_inj_of_len_eq`,
or `Finset.sum_pow_mul_eq_add_pow`-free argument `∑ u ∈ U, b ^ u < b ^ (max U + 1)`). -/
theorem sepFamily_card {l r G : ℕ} (hl : 2 ≤ l) (hr : 1 ≤ r) (hG : 1 ≤ G) (n : ℕ) :
    (sepFamily l r G n).card = 2 ^ n := by
  have hl1 : 1 < l := by omega
  -- sums of distinct powers determine the set
  have hpow : ∀ (b : ℕ), 2 ≤ b → ∀ U V : Finset ℕ, ∑ u ∈ U, b ^ u = ∑ u ∈ V, b ^ u → U = V := by
    intro b hb U V h
    have key : ∀ (f : ℕ → ℕ) (N : ℕ), Nat.ofDigits b ((List.range N).map f) =
        ∑ i ∈ Finset.range N, f i * b ^ i := by
      intro f N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
        simp [mul_comm]
    obtain ⟨N, hN⟩ : ∃ N, U ⊆ Finset.range N ∧ V ⊆ Finset.range N := by
      refine ⟨(U ∪ V).sup id + 1, ?_, ?_⟩ <;> intro x hx <;> simp only [Finset.mem_range] <;>
        have := Finset.le_sup (f := id) (Finset.mem_union.2 (by tauto : x ∈ U ∨ x ∈ V)) <;>
        simp at this <;> omega
    have hsum : ∀ W : Finset ℕ, W ⊆ Finset.range N →
        ∑ u ∈ W, b ^ u = ∑ i ∈ Finset.range N, (if i ∈ W then 1 else 0) * b ^ i := by
      intro W hW
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem]
      rw [Finset.inter_eq_right.2 hW]
    have hlt : ∀ (W : Finset ℕ) (i : ℕ), (if i ∈ W then 1 else 0) < b := by
      intro W i; split_ifs <;> omega
    have hL := Nat.ofDigits_inj_of_len_eq (by omega : 1 < b)
      (L1 := (List.range N).map fun i => if i ∈ U then 1 else 0)
      (L2 := (List.range N).map fun i => if i ∈ V then 1 else 0) (by simp)
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hlt U i)
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hlt V i)
      (by rw [key, key, ← hsum U hN.1, ← hsum V hN.2]; exact h)
    ext i
    by_cases hi : i < N
    · have := congrArg (fun L => L[i]?) hL
      simp [hi] at this
      clear hL hsum key
      by_cases h1 : i ∈ U <;> by_cases h2 : i ∈ V <;> simp [h1, h2] at this ⊢
    · constructor <;> intro hh
      · exact absurd (Finset.mem_range.1 (hN.1 hh)) hi
      · exact absurd (Finset.mem_range.1 (hN.2 hh)) hi
  have hinj : ∀ U V : Finset ℕ, sepNum l r G U = sepNum l r G V → U = V := by
    have hdiv : ∀ U : Finset ℕ, sepNum l r G U / l ^ sepB r G = ∑ u ∈ U, (l ^ G) ^ u := by
      intro U
      have hphi : 1 ≤ r.totient := Nat.totient_pos.2 (by omega)
      set T := G * r.totient with hT
      set t := (r - sepS l r G U % r) % r with ht
      have hTG : G ≤ T := by rw [hT]; nlinarith
      have htr : t ≤ r - 1 := by
        have : t < r := Nat.mod_lt _ (by omega)
        omega
      have hB : T * t + G ≤ sepB r G := by
        unfold sepB
        have : T * t ≤ T * (r - 1) := Nat.mul_le_mul_left _ htr
        rw [← hT]; omega
      have hP : 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (T * i) < l ^ sepB r G := by
        have h0 : ∑ i ∈ Finset.Icc 0 t, l ^ (T * i) = 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (T * i) := by
          have : Finset.Icc 0 t = insert 0 (Finset.Icc 1 t) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [this, Finset.sum_insert (by simp)]
          simp
        have hTinj : Function.Injective (fun i : ℕ => T * i) := fun a b h => by
          have : 0 < T := by omega
          exact Nat.eq_of_mul_eq_mul_left this h
        rw [← h0, ← Finset.sum_image (f := fun e => l ^ e) (fun a _ b _ h => hTinj h)]
        refine lt_of_lt_of_le (Nat.geomSum_lt hl (n := T * t + 1) ?_) ?_
        · intro k hk
          simp only [Finset.mem_image, Finset.mem_Icc] at hk
          obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hk
          have := Nat.mul_le_mul_left T hi
          omega
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hS : sepS l r G U = l ^ sepB r G * ∑ u ∈ U, (l ^ G) ^ u := by
        unfold sepS
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [pow_add, pow_mul]
      have hm : sepNum l r G U = (1 + ∑ i ∈ Finset.Icc 1 t, l ^ (T * i)) +
          l ^ sepB r G * ∑ u ∈ U, (l ^ G) ^ u := by
        rw [← hS]; unfold sepNum; rw [← ht, ← hT]
      rw [hm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add]
    intro U V h
    apply hpow (l ^ G) (by calc 2 ≤ l := hl
                              _ = l ^ 1 := (pow_one l).symm
                              _ ≤ l ^ G := Nat.pow_le_pow_right (by omega) hG)
    rw [← hdiv, ← hdiv, h]
  rw [sepFamily, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_range]
  intro U hU V hV h
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hU hV
  have := hinj _ _ h
  ext x
  have hx := congrArg (fun W => x ∈ W) this
  simp only [Finset.mem_insert, eq_iff_iff] at hx
  constructor
  · intro hu
    have := hx.1 (Or.inr hu)
    rcases this with rfl | h2
    · exact absurd (hU hu) (by simp)
    · exact h2
  · intro hv
    have := hx.2 (Or.inr hv)
    rcases this with rfl | h2
    · exact absurd (hV hv) (by simp)
    · exact h2

end Mathlab.Erdos700
