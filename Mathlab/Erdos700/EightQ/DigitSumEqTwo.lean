module

public import Mathlib

@[expose] public section

/-!
# Odd numbers with binary digit sum 2 are exactly `2^j + 1`

Step 5 of `targets/erdos/700-8q/TARGET.md`.
-/

namespace Mathlab.Erdos700

private lemma pos_sum_aux (m : ℕ) (hm : 0 < m) : 0 < (Nat.digits 2 m).sum := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    by_cases h : m % 2 = 0
    · have hp : 0 < m / 2 := by omega
      have := ih (m / 2) (by omega) hp
      omega
    · omega

private lemma sum_one_iff_aux (m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 m).sum = 1 ↔ ∃ i : ℕ, m = 2 ^ i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    constructor
    · intro h
      by_cases h0 : m % 2 = 0
      · have hp : 0 < m / 2 := by omega
        have h' : (Nat.digits 2 (m / 2)).sum = 1 := by omega
        obtain ⟨i, hi⟩ := (ih (m / 2) (by omega) hp).1 h'
        exact ⟨i + 1, by rw [pow_succ]; omega⟩
      · have h' : (Nat.digits 2 (m / 2)).sum = 0 := by omega
        by_cases hp : 0 < m / 2
        · have := pos_sum_aux _ hp; omega
        · exact ⟨0, by simp; omega⟩
    · rintro ⟨i, hi⟩
      cases i with
      | zero => subst hi; simp
      | succ i =>
        have hpos : 0 < 2 ^ i := by positivity
        have h0 : m % 2 = 0 := by rw [hi, pow_succ]; omega
        have hm2 : m / 2 = 2 ^ i := by rw [hi, pow_succ]; omega
        have := (ih (2 ^ i) (by rw [hi, pow_succ]; omega) hpos).2 ⟨i, rfl⟩
        rw [h0, hm2]; omega

/-- For odd `x > 1`: `s(x) = 2` iff `x = 2^j + 1` for some `j`.

Proof sketch. `Nat.digits_def' : 1 < b → 0 < n → b.digits n = n % b :: b.digits (n / b)` gives
`s(x) = 1 + s(x / 2)` with `x = 2 * (x / 2) + 1`, `x / 2 ≥ 1`. So it suffices to prove, for
`m ≥ 1`, `s(m) = 1 ↔ ∃ i, m = 2^i` (strong induction on `m` with `Nat.digits_def'`:
`m` even gives `s(m) = s(m/2)`; `m` odd gives `s(m) = 1 + s(m/2)`, so `s(m/2) = 0`, `m/2 = 0`,
`m = 1 = 2^0`; a positive number has positive digit sum). Then `x = 2 * 2^i + 1 = 2^(i+1) + 1`.
Conversely `x = 2^j + 1` odd and `> 1` forces `j ≥ 1`, and
`Nat.digits_base_pow_mul : 1 < b → 0 < m → b.digits (b ^ k * m) = List.replicate k 0 ++ b.digits m`
or `Nat.digits_append_zeroes_append_digits` computes the digits. -/
theorem digits_two_sum_eq_two_iff_of_odd {x : ℕ} (hx : Odd x) (h1 : 1 < x) :
    (Nat.digits 2 x).sum = 2 ↔ ∃ j : ℕ, x = 2 ^ j + 1 := by
  obtain ⟨y, hy⟩ := hx
  have hypos : 0 < y := by omega
  have hd : (Nat.digits 2 x).sum = 1 + (Nat.digits 2 y).sum := by
    rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
    have : x % 2 = 1 := by omega
    have h2 : x / 2 = y := by omega
    rw [this, h2]
  rw [hd]
  constructor
  · intro h
    have h' : (Nat.digits 2 y).sum = 1 := by omega
    obtain ⟨i, hi⟩ := (sum_one_iff_aux y hypos).1 h'
    exact ⟨i + 1, by rw [pow_succ]; omega⟩
  · rintro ⟨j, hj⟩
    cases j with
    | zero => simp at hj; omega
    | succ i =>
      rw [pow_succ] at hj
      have : y = 2 ^ i := by omega
      have := (sum_one_iff_aux y hypos).2 ⟨i, this⟩
      omega

end Mathlab.Erdos700
