module

public import Mathlib

@[expose] public section

/-!
# Binary digit sum of an odd number greater than 1 is at least 2

Step 4 of `targets/erdos/700-8q/TARGET.md` (the lower bound `s(q), s(3q) ≥ 2`).
-/

namespace Mathlab.Erdos700

/-- An odd `x > 1` has at least two binary digits equal to `1`.

Proof sketch: `Nat.digits_def' : 1 < b → 0 < n → b.digits n = n % b :: b.digits (n / b)`
gives `s(x) = x % 2 + s(x / 2) = 1 + s(x / 2)`, and `x / 2 ≥ 1` has digit sum `≥ 1`
(apply `Nat.digits_def'` once more, or `Nat.digits_ne_nil_iff_ne_zero` plus
`Nat.getLast_digit_ne_zero`, or strong induction: a positive number has positive digit sum). -/
theorem two_le_digits_two_sum_of_odd {x : ℕ} (hx : Odd x) (h1 : 1 < x) :
    2 ≤ (Nat.digits 2 x).sum := by
  have key : ∀ n : ℕ, 0 < n → 1 ≤ (Nat.digits 2 n).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]
      by_cases h : n % 2 = 1
      · omega
      · have := ih (n / 2) (by omega) (by omega)
        omega
  have hx1 : x % 2 = 1 := Nat.odd_iff.mp hx
  rw [Nat.digits_def' (by norm_num) (by omega), List.sum_cons]
  have := key (x / 2) (by omega)
  omega

end Mathlab.Erdos700
