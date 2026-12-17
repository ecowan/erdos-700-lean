module

public import Mathlib
public import Mathlab.Erdos700.Families.DigitSum3Even
public import Mathlab.Erdos700.Families.DigitSum3EqTwo

@[expose] public section

/-!
# `m > 9`, `3 ∤ m` with `s₃(2m) ≤ 3`

Step 9b of `targets/erdos/700-classify/TARGET.md` (P3 §3, REPROVE-thin S8, second half).
-/

namespace Mathlab.Erdos700

/-- For every `m`: (`m > 9`, `3 ∤ m`, `s₃(2m) < 4`) iff `2m = 3^i + 1` for some `i ≥ 3`.

Proof sketch: `s₃(x) ≡ x (mod 2)` (`Nat.modEq_digits_sum 2 3 (by norm_num) x`), so `s₃(2m)` is
even; with `two_le_digits_three_sum_of_even` it is `≥ 2`, so `< 4` means `= 2`.
`digits_three_sum_eq_two_iff : ¬ 3 ∣ x → (s₃(x) = 2 ↔ ∃ i, x = 3 ^ i + 1)` at `x = 2m`
(`3 ∤ 2m` by `Nat.Prime.dvd_mul`). `2m > 18` forces `i ≥ 3` (else `3^i ≤ 9`).
Converse: `2m = 3^i + 1`, `i ≥ 3` gives `2m ≥ 28`, and `3 ∣ m` would give `3 ∣ 3^i + 1`, hence
`3 ∣ 1`. -/
theorem nine_digit_char (m : ℕ) :
    (9 < m ∧ ¬ 3 ∣ m ∧ (Nat.digits 3 (2 * m)).sum < 4) ↔ ∃ i, 3 ≤ i ∧ 2 * m = 3 ^ i + 1 := by
  have h3 : ¬ 3 ∣ 2 * m ↔ ¬ 3 ∣ m := by omega
  constructor
  · rintro ⟨h9, hm, hs⟩
    have hmod := Nat.modEq_digits_sum 2 3 (by norm_num) (2 * m)
    have hev : Even (Nat.digits 3 (2 * m)).sum := by
      have : (Nat.digits 3 (2 * m)).sum % 2 = 0 := by
        have := hmod.symm; unfold Nat.ModEq at this; omega
      exact Nat.even_iff.mpr this
    have h2 := two_le_digits_three_sum_of_even (m := 2 * m) (by simp) (by omega)
    have hs2 : (Nat.digits 3 (2 * m)).sum = 2 := by
      obtain ⟨k, hk⟩ := hev; omega
    obtain ⟨i, hi⟩ := (digits_three_sum_eq_two_iff (h3.mpr hm)).mp hs2
    refine ⟨i, ?_, hi⟩
    by_contra hlt
    push Not at hlt
    have : 3 ^ i ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rintro ⟨i, hi, h⟩
    have h27 : 3 ^ 3 ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have hd : 3 ∣ 3 ^ i := dvd_pow_self 3 (by omega)
    have hm : ¬ 3 ∣ m := by
      intro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := hd
      omega
    refine ⟨by omega, hm, ?_⟩
    rw [(digits_three_sum_eq_two_iff (h3.mpr hm)).mpr ⟨i, h⟩]
    norm_num

end Mathlab.Erdos700
