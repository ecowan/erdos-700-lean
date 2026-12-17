module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# `m(U) > d`

Step PA6 of `targets/erdos/700-classify/TARGET.md` (P1 Theorem P1 (c)).
-/

namespace Mathlab.Erdos700

/-- Members of `sepFamily l r G n` with `n ≥ a` are `> l^a r` (given `r ≤ l^G`).

Proof sketch: `obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hm`. `sepNum l r G (insert n U) ≥
1 + sepS l r G (insert n U) ≥ 1 + l ^ (sepB r G + G * n)` (`Finset.single_le_sum`,
`Finset.mem_insert_self`). `sepB r G ≥ G` and `G * n ≥ n ≥ a`, so
`l ^ (sepB r G + G * n) ≥ l ^ G * l ^ a ≥ r * l ^ a` (`pow_add`, `Nat.pow_le_pow_right`). -/
theorem sepFamily_gt {l r G a : ℕ} (hl : 2 ≤ l) (hG : 1 ≤ G) (hrG : r ≤ l ^ G) {n m : ℕ}
    (han : a ≤ n) (hm : m ∈ sepFamily l r G n) : l ^ a * r < m := by
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hm
  have h1 : l ^ (sepB r G + G * n) ≤ sepS l r G (insert n U) :=
    Finset.single_le_sum (f := fun u => l ^ (sepB r G + G * u)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_insert_self n U)
  have h2 : G + a ≤ sepB r G + G * n := by
    unfold sepB
    nlinarith [Nat.zero_le (G * r.totient * (r - 1))]
  have h3 : l ^ (G + a) ≤ l ^ (sepB r G + G * n) := Nat.pow_le_pow_right (by omega) h2
  have h4 : r * l ^ a ≤ l ^ (G + a) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hrG
  have h5 : sepS l r G (insert n U) + 1 ≤ sepNum l r G (insert n U) := by
    unfold sepNum; omega
  rw [mul_comm]; omega

end Mathlab.Erdos700
