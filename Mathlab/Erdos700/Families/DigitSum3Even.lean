module

public import Mathlib

@[expose] public section

/-!
# Base-3 digit sum of a positive even number is at least 2

Step 5 of `research/erdos-700-reprove-9q/reprove.md` (`s₃(2q) ≥ 2`: it is `≥ 1` and even);
the `j = 3` bullet of `targets/erdos/700-families/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- A positive even `m` has base-3 digit sum at least `2`.

Proof sketch: (i) parity: `Nat.modEq_digits_sum (b b' : ℕ) (h : b' % b = 1) (n : ℕ) :
n ≡ (b'.digits n).sum [MOD b]` at `b = 2`, `b' = 3` gives `(Nat.digits 3 m).sum % 2 = m % 2 = 0`
(unfold `Nat.ModEq`; `Nat.even_iff`).
(ii) positivity: for `0 < n`, `0 < (Nat.digits 3 n).sum` by strong induction with
`Nat.digits_def' : 1 < b → 0 < n → b.digits n = n % b :: b.digits (n / b)` and
`List.sum_cons` (see `pos_sum_aux` in `EightQ/DigitSumEqTwo.lean` for the base-2 template).
Then `omega`. -/
theorem two_le_digits_three_sum_of_even {m : ℕ} (hm : Even m) (h0 : 0 < m) :
    2 ≤ (Nat.digits 3 m).sum := by
  have key : ∀ n : ℕ, 0 < n → 1 ≤ (Nat.digits 3 n).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]
      by_cases h : n % 3 = 0
      · have := ih (n / 3) (by omega) (by omega)
        omega
      · omega
  have hmod := Nat.modEq_digits_sum 2 3 (by norm_num) m
  have h2 : m % 2 = 0 := Nat.even_iff.mp hm
  unfold Nat.ModEq at hmod
  have := key m h0
  omega

end Mathlab.Erdos700
