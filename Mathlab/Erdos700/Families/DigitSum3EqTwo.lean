module

public import Mathlib

@[expose] public section

/-!
# Numbers prime to 3 with base-3 digit sum 2 are exactly `3^i + 1`

Tools (T4)-(T6) and step 8 of `research/erdos-700-reprove-9q/reprove.md`; the last clause of
the `j = 3` bullet of `targets/erdos/700-families/TARGET.md`.
-/

namespace Mathlab.Erdos700

private lemma pos_sum3_aux (m : ℕ) (hm : 0 < m) : 0 < (Nat.digits 3 m).sum := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    by_cases h : m % 3 = 0
    · have hp : 0 < m / 3 := by omega
      have := ih (m / 3) (by omega) hp
      omega
    · omega

private lemma sum3_one_iff_aux (m : ℕ) (hm : 0 < m) :
    (Nat.digits 3 m).sum = 1 ↔ ∃ i : ℕ, m = 3 ^ i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
    constructor
    · intro h
      by_cases h0 : m % 3 = 0
      · have hp : 0 < m / 3 := by omega
        have h' : (Nat.digits 3 (m / 3)).sum = 1 := by omega
        obtain ⟨i, hi⟩ := (ih (m / 3) (by omega) hp).1 h'
        exact ⟨i + 1, by rw [pow_succ]; omega⟩
      · have h' : (Nat.digits 3 (m / 3)).sum = 0 := by omega
        by_cases hp : 0 < m / 3
        · have := pos_sum3_aux _ hp; omega
        · exact ⟨0, by simp; omega⟩
    · rintro ⟨i, hi⟩
      cases i with
      | zero => subst hi; simp
      | succ i =>
        have hpos : 0 < 3 ^ i := by positivity
        have h0 : m % 3 = 0 := by rw [hi, pow_succ]; omega
        have hm2 : m / 3 = 3 ^ i := by rw [hi, pow_succ]; omega
        have := (ih (3 ^ i) (by rw [hi, pow_succ]; omega) hpos).2 ⟨i, rfl⟩
        rw [h0, hm2]; omega

/-- For `3 ∤ m`: `s₃(m) = 2 ↔ ∃ i, m = 3^i + 1`. (`i = 0` is `m = 2`, digit sum `2`.)

Proof sketch (template: `EightQ/DigitSumEqTwo.lean`, which does the base-2 analogue with
private helpers `pos_sum_aux`, `sum_one_iff_aux`). Helpers to prove first, by strong induction
using `Nat.digits_def' : 1 < b → 0 < n → b.digits n = n % b :: b.digits (n / b)` and
`List.sum_cons`:
* (T4) `0 < n → 0 < (Nat.digits 3 n).sum`;
* (T5) `0 < n → ((Nat.digits 3 n).sum = 1 ↔ ∃ j, n = 3 ^ j)` (cases on `n % 3 ∈ {0,1,2}`;
  for `⇐` use `Nat.digits_base_mul` / `pow_succ` and induction on `j`).
Main: `m > 0` since `3 ∤ m`; `m = m % 3 + 3 * (m / 3)` with `m % 3 ∈ {1, 2}`.
`⇒`: `m % 3 = 2` forces `s₃(m/3) = 0`, so `m / 3 = 0`, `m = 2 = 3^0 + 1`; `m % 3 = 1` forces
`s₃(m/3) = 1`, so `m / 3 = 3^j`, `m = 3^(j+1) + 1`.
`⇐`: `i = 0`: `decide`/`norm_num`; `i = j + 1`: `(3^(j+1) + 1) % 3 = 1`,
`(3^(j+1) + 1) / 3 = 3^j` (`pow_succ`, `omega`), then (T5). -/
theorem digits_three_sum_eq_two_iff {m : ℕ} (h3 : ¬ 3 ∣ m) :
    (Nat.digits 3 m).sum = 2 ↔ ∃ i : ℕ, m = 3 ^ i + 1 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ dvd_zero 3) h3
    · exact h
  have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rw [Nat.digits_def' (by norm_num) hm, List.sum_cons]
  constructor
  · intro h
    rcases hm3 with h1 | h2
    · have h' : (Nat.digits 3 (m / 3)).sum = 1 := by omega
      have hp : 0 < m / 3 := by
        by_contra hp
        have : m / 3 = 0 := by omega
        rw [this] at h'; simp at h'
      obtain ⟨i, hi⟩ := (sum3_one_iff_aux _ hp).1 h'
      exact ⟨i + 1, by rw [pow_succ]; omega⟩
    · have h' : (Nat.digits 3 (m / 3)).sum = 0 := by omega
      by_cases hp : 0 < m / 3
      · have := pos_sum3_aux _ hp; omega
      · exact ⟨0, by simp; omega⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      have : m = 2 := by simpa using hi
      subst this; simp
    | succ i =>
      have hpos : 0 < 3 ^ i := by positivity
      have h1 : m % 3 = 1 := by rw [hi, pow_succ]; omega
      have hm2 : m / 3 = 3 ^ i := by rw [hi, pow_succ]; omega
      have := (sum3_one_iff_aux (3 ^ i) hpos).2 ⟨i, rfl⟩
      rw [h1, hm2]; omega

end Mathlab.Erdos700
