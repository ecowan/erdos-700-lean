module

public import Mathlib

@[expose] public section

/-!
# The four kinds of composite `d ∉ {4, 8, 9}`

Step P1 of `targets/erdos/700-classify/TARGET.md` (the case split of Theorem A).
-/

namespace Mathlab.Erdos700

/-- A composite `d ∉ {4, 8, 9}` is `l^a r` with `l ∤ r`, `r ≥ 2`, or `2^a` with `a ≥ 4`, or
`3^a` with `a ≥ 3`, or `l^a` with `l ≥ 5` prime and `a ≥ 2`.

Proof sketch: `l := d.minFac` is prime and divides `d`.
`Nat.exists_eq_pow_mul_and_not_dvd (hn : n ≠ 0) (p) (hp : p ≠ 1) : ∃ e n', ¬ p ∣ n' ∧ n = p ^ e * n'`
gives `d = l ^ e * r`, `¬ l ∣ r`; `e ≥ 1` since `l ∣ d`; `r ≠ 0`. If `r ≥ 2`: first case.
If `r = 1`: `d = l ^ e`, `e ≠ 1` (not prime), so `e ≥ 2`; `l = 2` excludes `e = 2, 3`
(`d = 4, 8`), `l = 3` excludes `e = 2` (`d = 9`), and a prime `l ∉ {2, 3}` is `≥ 5`
(`l = 4` is not prime). -/
theorem composite_cases {d : ℕ} (hd : 2 ≤ d) (hp : ¬ d.Prime) (h4 : d ≠ 4) (h8 : d ≠ 8)
    (h9 : d ≠ 9) :
    (∃ l a r, l.Prime ∧ 1 ≤ a ∧ 2 ≤ r ∧ ¬ l ∣ r ∧ d = l ^ a * r) ∨
    (∃ a, 4 ≤ a ∧ d = 2 ^ a) ∨
    (∃ a, 3 ≤ a ∧ d = 3 ^ a) ∨
    (∃ l a, l.Prime ∧ 5 ≤ l ∧ 2 ≤ a ∧ d = l ^ a) := by
  have hl : d.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨e, r, hr, hdr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : d ≠ 0) d.minFac hl.ne_one
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      simp at hdr
      exact absurd (hdr ▸ Nat.minFac_dvd d) hr
    · exact h
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hdr; omega
  by_cases h2 : 2 ≤ r
  · exact Or.inl ⟨_, e, _, hl, he, h2, hr, hdr⟩
  · have hr1 : r = 1 := by omega
    subst hr1
    simp only [mul_one] at hdr
    generalize d.minFac = l at *
    have he2 : 2 ≤ e := by
      by_contra h
      have : e = 1 := by omega
      subst this
      simp at hdr; exact hp (hdr ▸ hl)
    subst hdr
    by_cases hl2 : l = 2
    · subst hl2
      refine Or.inr (Or.inl ⟨e, ?_, rfl⟩)
      by_contra h
      have : e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl <;> simp_all
    by_cases hl3 : l = 3
    · subst hl3
      refine Or.inr (Or.inr (Or.inl ⟨e, ?_, rfl⟩))
      by_contra h
      have : e = 2 := by omega
      subst this; simp_all
    have hl4 : l ≠ 4 := by rintro rfl; norm_num at hl
    have := hl.two_le
    exact Or.inr (Or.inr (Or.inr ⟨l, e, hl, by omega, he2, rfl⟩))

end Mathlab.Erdos700
