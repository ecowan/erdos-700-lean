module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# `m(U)` is a sum of `G`-separated powers of `l`

Step PA2 of `targets/erdos/700-classify/TARGET.md` (P1 §3, "E(U) is G-separated and its three
parts are disjoint").
-/

namespace Mathlab.Erdos700

/-- `sepNum l r G U = ∑_{e ∈ E} l^e` for a `G`-separated set `E`.

Proof sketch: with `T = G * r.totient`, `t = (r - sepS l r G U % r) % r` and `B = sepB r G`,
take `E = insert 0 ((Finset.Icc 1 t).image (T * ·)) ∪ U.image (B + G * ·)`. The maps are
injective (`T ≥ G ≥ 1` since `r.totient ≥ 1` for `r ≥ 1`), so `Finset.sum_image` applies; the
three parts are disjoint and `G`-separated because `t ≤ r - 1` (`Nat.mod_lt`) gives
`T * t ≤ T * (r - 1) = B - G`, `T * i` are multiples of `T ≥ G`, and `B + G * u` differ by
multiples of `G` (`Finset.sum_union`, `Finset.sum_insert`). -/
theorem sepNum_eq_sum {l r G : ℕ} (hr : 1 ≤ r) (hG : 1 ≤ G) (U : Finset ℕ) :
    ∃ E : Finset ℕ, (∀ e ∈ E, ∀ e' ∈ E, e < e' → e + G ≤ e') ∧
      sepNum l r G U = ∑ e ∈ E, l ^ e := by
  set T := G * r.totient with hT
  set t := (r - sepS l r G U % r) % r with ht
  have hphi : 1 ≤ r.totient := Nat.totient_pos.2 (by omega)
  have hTG : G ≤ T := by rw [hT]; nlinarith
  have htr : t ≤ r - 1 := by
    have : t < r := Nat.mod_lt _ (by omega)
    omega
  have hB : T * t + G ≤ sepB r G := by
    unfold sepB
    have : T * t ≤ T * (r - 1) := Nat.mul_le_mul_left _ htr
    rw [← hT]; omega
  have hTinj : Function.Injective (fun i : ℕ => T * i) := fun a b h => by
    have : 0 < T := by omega
    exact Nat.eq_of_mul_eq_mul_left this h
  have hBinj : Function.Injective (fun u : ℕ => sepB r G + G * u) := fun a b h => by
    have : 0 < G := by omega
    exact Nat.eq_of_mul_eq_mul_left this (Nat.add_left_cancel h)
  refine ⟨(Finset.Icc 0 t).image (fun i => T * i) ∪ U.image (fun u => sepB r G + G * u), ?_, ?_⟩
  · intro e he e' he' hlt
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at he he'
    rcases he with ⟨i, ⟨-, hi⟩, rfl⟩ | ⟨u, -, rfl⟩ <;>
    rcases he' with ⟨j, ⟨-, hj⟩, rfl⟩ | ⟨v, -, rfl⟩
    · have : i < j := by
        by_contra h; push Not at h; have := Nat.mul_le_mul_left T h; omega
      have := Nat.mul_le_mul_left T (show i + 1 ≤ j by omega)
      nlinarith
    · have := Nat.mul_le_mul_left T hi; omega
    · have := Nat.mul_le_mul_left T hj; omega
    · have : u < v := by
        by_contra h; push Not at h; have := Nat.mul_le_mul_left G h; omega
      have := Nat.mul_le_mul_left G (show u + 1 ≤ v by omega)
      nlinarith
  · have hdisj : Disjoint ((Finset.Icc 0 t).image (fun i => T * i))
        (U.image (fun u => sepB r G + G * u)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
      obtain ⟨i, ⟨-, hi⟩, rfl⟩ := h1
      obtain ⟨u, -, hu⟩ := h2
      have := Nat.mul_le_mul_left T hi
      omega
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hTinj h),
      Finset.sum_image (fun a _ b _ h => hBinj h)]
    have h0 : ∑ i ∈ Finset.Icc 0 t, l ^ (T * i) = 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (T * i) := by
      have : Finset.Icc 0 t = insert 0 (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      simp
    rw [h0]
    unfold sepNum sepS
    rfl

end Mathlab.Erdos700
