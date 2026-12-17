module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.AbsorbVal
public import Mathlab.Erdos700.EightQ.Values

@[expose] public section

/-!
# `L 8` as a binary digit-sum condition

Step 8a of `targets/erdos/700-classify/TARGET.md` (P3 §2, REPROVE-thin S7, first half).
-/

namespace Mathlab.Erdos700

/-- `m ∈ L 8 ↔ m > 8`, `m` odd, and `s₂(m) < 3` or `s₂(3m) < 3`.

Proof sketch: `Nat.Coprime m 8 ↔ Odd m` (`8 = 2 ^ 3`, `Nat.Coprime.pow_right`,
`Nat.coprime_two_right`). The only prime `l ∣ 8` is `2`;
`padicValNat 2 8 = 3`. `j ∈ {1, …, 7}` (`interval_cases j`):
* `j = 1, 3, 5, 7`: `padicValNat_le_padicValNat_choose_mul` gives `3 ≤ v`, not a witness;
* `j = 4`: `padicValNat_two_choose_eight_four m : v₂(C(8m, 4m)) = s₂(m)`;
* `j = 2`: `padicValNat_two_choose_eight_two m : v₂(C(8m, 2m)) = s₂(3m)`;
* `j = 6`: `Nat.choose_symm_of_eq_add` (`8m = 6m + 2m`) reduces to `j = 2`.
Converse: witnesses `j = 4`, resp. `j = 2`. -/
theorem mem_L_eight_iff (m : ℕ) :
    m ∈ L 8 ↔ 8 < m ∧ Odd m ∧
      ((Nat.digits 2 m).sum < 3 ∨ (Nat.digits 2 (3 * m)).sum < 3) := by
  have hv8 : padicValNat 2 8 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, pv_prime_pow]
  have hcop : ∀ m : ℕ, Nat.Coprime m 8 ↔ Odd m := by
    intro m
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by norm_num),
      Nat.coprime_two_right]
  constructor
  · rintro ⟨hm8, hc, l, hl, hld, j, hj1, hj8, hlt⟩
    have hl2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1
      (hl.dvd_of_dvd_pow (n := 3) (by norm_num; exact hld))
    subst hl2
    have hodd := (hcop m).1 hc
    have hmo : ¬ 2 ∣ m := by
      intro h
      have := Nat.Coprime.coprime_dvd_left h hc
      norm_num at this
    rw [hv8] at hlt
    refine ⟨hm8, hodd, ?_⟩
    interval_cases j
    · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 8) (j := 1) (m := m)
        Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
      rw [hv8] at this; omega
    · right
      rw [padicValNat_two_choose_eight_two] at hlt; exact hlt
    · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 8) (j := 3) (m := m)
        Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
      rw [hv8] at this; omega
    · left
      rw [padicValNat_two_choose_eight_four] at hlt; exact hlt
    · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 8) (j := 5) (m := m)
        Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
      rw [hv8] at this; omega
    · right
      have e : (8 * m).choose (6 * m) = (8 * m).choose (2 * m) :=
        Nat.choose_symm_of_eq_add (by ring)
      rw [e, padicValNat_two_choose_eight_two] at hlt; exact hlt
    · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 8) (j := 7) (m := m)
        Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
      rw [hv8] at this; omega
  · rintro ⟨hm8, hodd, h⟩
    refine ⟨hm8, (hcop m).2 hodd, 2, Nat.prime_two, by norm_num, ?_⟩
    rcases h with h | h
    · refine ⟨4, by norm_num, by norm_num, ?_⟩
      rw [hv8, padicValNat_two_choose_eight_four]; exact h
    · refine ⟨2, by norm_num, by norm_num, ?_⟩
      rw [hv8, padicValNat_two_choose_eight_two]; exact h

end Mathlab.Erdos700
