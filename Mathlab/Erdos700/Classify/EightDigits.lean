module

public import Mathlib
public import Mathlab.Erdos700.EightQ.DigitSumOdd
public import Mathlab.Erdos700.EightQ.DigitSumEqTwo

@[expose] public section

/-!
# Odd `m > 8` with `s₂(m) ≤ 2` or `s₂(3m) ≤ 2`

Step 8b of `targets/erdos/700-classify/TARGET.md` (P3 §2, REPROVE-thin S7, second half).
-/

namespace Mathlab.Erdos700

/-- For every `m`: (`m > 8`, `m` odd, and `s₂(m) < 3` or `s₂(3m) < 3`) iff `m = 2^i + 1` with
`i ≥ 3`, or `3m = 2^i + 1` with `i ≥ 5` odd.

Proof sketch: `m` and `3m` are odd and `> 1`, so
`two_le_digits_two_sum_of_odd` turns `< 3` into `= 2`, and
`digits_two_sum_eq_two_iff_of_odd : Odd x → 1 < x → (s₂(x) = 2 ↔ ∃ j, x = 2 ^ j + 1)` gives the
shape. Index bounds: `m = 2^i + 1 > 8` forces `i ≥ 3` (otherwise `2^i ≤ 4`, use
`Nat.pow_le_pow_right`); `3m = 2^i + 1 > 24` forces `i ≥ 5`. Parity: `2^i ≡ (-1)^i (mod 3)`, so
`3 ∣ 2^i + 1` forces `i` odd (`Nat.pow_mod`, or write `i = 2k` and use `4^k % 3 = 1`).
Converse: `2^i + 1` is odd and `> 8` for `i ≥ 3`; if `3m = 2^i + 1`, `i ≥ 5`, then `m` is odd
and `m ≥ 11`. -/
theorem eight_digit_char (m : ℕ) :
    (8 < m ∧ Odd m ∧ ((Nat.digits 2 m).sum < 3 ∨ (Nat.digits 2 (3 * m)).sum < 3)) ↔
      (∃ i, 3 ≤ i ∧ m = 2 ^ i + 1) ∨ (∃ i, 5 ≤ i ∧ Odd i ∧ 3 * m = 2 ^ i + 1) := by
  have h3 : ∀ i : ℕ, 3 ∣ 2 ^ i + 1 → Odd i := by
    intro i hi
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨k, hk⟩ := hne
    have : 2 ^ i = 4 ^ k := by rw [hk, ← two_mul, pow_mul]; norm_num
    have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  constructor
  · rintro ⟨h8, hodd, hs | hs⟩
    · have h2 : (Nat.digits 2 m).sum = 2 := by
        have := two_le_digits_two_sum_of_odd hodd (by omega)
        omega
      obtain ⟨j, hj⟩ := (digits_two_sum_eq_two_iff_of_odd hodd (by omega)).1 h2
      left
      refine ⟨j, ?_, hj⟩
      by_contra hlt
      have : j ≤ 2 := by omega
      have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
      omega
    · have hodd3 : Odd (3 * m) := Odd.mul (by decide) hodd
      have h2 : (Nat.digits 2 (3 * m)).sum = 2 := by
        have := two_le_digits_two_sum_of_odd hodd3 (by omega)
        omega
      obtain ⟨j, hj⟩ := (digits_two_sum_eq_two_iff_of_odd hodd3 (by omega)).1 h2
      right
      refine ⟨j, ?_, h3 j (by omega), hj⟩
      by_contra hlt
      have : j ≤ 4 := by omega
      have : 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) this
      omega
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, _, h⟩)
    · have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      refine ⟨by omega, ?_, Or.inl ?_⟩
      · have : Even (2 ^ i) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
        exact this.add_one
      · have hodd : Odd (2 ^ i + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩ : Even (2 ^ i)).add_one
        have := (digits_two_sum_eq_two_iff_of_odd hodd (by omega)).2 ⟨i, rfl⟩
        omega
    · have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hodd3 : Odd (3 * m) := by
        rw [h]; exact (Nat.even_pow.2 ⟨even_two, by omega⟩ : Even (2 ^ i)).add_one
      have hodd : Odd m := (Nat.odd_mul.1 hodd3).2
      refine ⟨by omega, hodd, Or.inr ?_⟩
      have := (digits_two_sum_eq_two_iff_of_odd hodd3 (by omega)).2 ⟨i, h⟩
      omega

end Mathlab.Erdos700
