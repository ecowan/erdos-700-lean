module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# `m(U) < l^(B + G n + 1)`

Step PA5 of `targets/erdos/700-classify/TARGET.md` (P1 Theorem P1 (d), upper bound).
-/

namespace Mathlab.Erdos700

/-- Members of `sepFamily l r G n` are `< (l^G)^(n + sepB r G + 1)`.

Proof sketch: `obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hm`. `sepNum` is a sum of distinct
powers of `l` with exponents `≤ sepB r G + G * n` (see `SepSum.lean`: the padding exponents are
`≤ sepB r G - G`, and `u ≤ n` for `u ∈ insert n U`, `U ⊆ range n`), so it is
`≤ ∑ i ∈ range (B + G n + 1), l ^ i < l ^ (B + G n + 1)` (`Nat.geomSum_lt` or
`Nat.geomSum_eq`). Finally `B + G n + 1 ≤ G * (n + (B + 1))` because `G ≥ 1`
(`pow_mul`, `Nat.pow_le_pow_right`). -/
theorem sepFamily_lt {l r G : ℕ} (hl : 2 ≤ l) (hr : 1 ≤ r) (hG : 1 ≤ G) {n m : ℕ}
    (hm : m ∈ sepFamily l r G n) : m < (l ^ G) ^ (n + (sepB r G + 1)) := by
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hm
  have hUn : ∀ u ∈ insert n U, u ≤ n := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | h
    · exact le_rfl
    · exact (Finset.mem_range.1 (Finset.mem_powerset.1 hU h)).le
  set V := insert n U with hV
  set t := (r - sepS l r G V % r) % r with ht
  have htr : t < r := Nat.mod_lt _ (by omega)
  have hφ : 1 ≤ r.totient := Nat.totient_pos.2 (by omega)
  have hl0 : 0 < l := by omega
  set B := sepB r G with hB
  have hE1 : ∀ i ∈ Finset.range (t+1), G * r.totient * i < B := by
    intro i hi
    have : i ≤ r - 1 := by have := Finset.mem_range.1 hi; omega
    have h1 : G * r.totient * i ≤ G * r.totient * (r - 1) := Nat.mul_le_mul_left _ this
    simp only [hB, sepB]; omega
  have hsum : sepNum l r G V
      = ∑ e ∈ (Finset.range (t+1)).image (fun i => G * r.totient * i) ∪
          V.image (fun u => B + G * u), l ^ e := by
    have hdisj : Disjoint ((Finset.range (t+1)).image (fun i => G * r.totient * i))
        (V.image (fun u => B + G * u)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨u, _, hu⟩ := Finset.mem_image.1 hb
      have := hE1 i hi
      omega
    rw [Finset.sum_union hdisj]
    have hGφ : 0 < G * r.totient := Nat.mul_pos (by omega) hφ
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hGφ h),
      Finset.sum_image (fun a _ b _ h => by simpa using Nat.eq_of_mul_eq_mul_left (by omega : 0 < G) (by omega : G * a = G * b))]
    rw [Finset.sum_range_succ', sepNum]
    have : ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i)
        = ∑ i ∈ Finset.range t, l ^ (G * r.totient * (i + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => l ^ (G * r.totient * i)) 0 t 1]
      rfl
    rw [← ht] at *
    simp only [sepS] at *
    rw [this]; simp; ring
  rw [hsum]
  have hlt : ∑ e ∈ (Finset.range (t+1)).image (fun i => G * r.totient * i) ∪
          V.image (fun u => B + G * u), l ^ e < l ^ (B + G * n + 1) := by
    apply Nat.geomSum_lt hl
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      have := hE1 i hi
      nlinarith
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      have := hUn u hu
      nlinarith
  refine hlt.trans_le ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hl0
  have : B ≤ G * B := Nat.le_mul_of_pos_left _ hG
  nlinarith

end Mathlab.Erdos700
