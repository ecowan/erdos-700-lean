module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat

@[expose] public section

/-!
# Legendre/Kummer at `p = 2`, in subtraction-free form

Carries step 4 of `targets/erdos/700-8q/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `v₂(C(n,k)) + s(n) = s(k) + s(n-k)` for `k ≤ n`, with `s` the binary digit sum.

Mathlib (root namespace, `[hp : Fact p.Prime]`):
`sub_one_mul_padicValNat_choose_eq_sub_sum_digits :
  k ≤ n → (p - 1) * padicValNat p (n.choose k)
    = (p.digits k).sum + (p.digits (n - k)).sum - (p.digits n).sum`.
The subtraction there is truncated, so one also needs `s(n) ≤ s(k) + s(n-k)`. A route that
avoids that: `sub_one_mul_padicValNat_factorial (n) : (p - 1) * padicValNat p n ! = n - (p.digits n).sum`,
`Nat.digit_sum_le p n : (p.digits n).sum ≤ n`,
`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (Nat.factorial (n - k)) = n !`,
`padicValNat.mul` (needs both factors `≠ 0`), then `omega`. -/
theorem padicValNat_two_choose_add_digits {n k : ℕ} (h : k ≤ n) :
    padicValNat 2 (n.choose k) + (Nat.digits 2 n).sum =
      (Nat.digits 2 k).sum + (Nat.digits 2 (n - k)).sum := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : n.choose k ≠ 0 := (Nat.choose_pos h).ne'
  have hk : (Nat.factorial k) ≠ 0 := Nat.factorial_ne_zero k
  have hnk : (Nat.factorial (n - k)) ≠ 0 := Nat.factorial_ne_zero _
  have hmul : padicValNat 2 (Nat.factorial n) =
      padicValNat 2 (n.choose k) + padicValNat 2 (Nat.factorial k) + padicValNat 2 ((Nat.factorial (n - k))) := by
    rw [← Nat.choose_mul_factorial_mul_factorial h,
      pv_mul (mul_ne_zero hc hk) hnk, pv_mul hc hk]
  have h1 := pv_sub_one_mul_factorial (p := 2) n
  have h2 := pv_sub_one_mul_factorial (p := 2) k
  have h3 := pv_sub_one_mul_factorial (p := 2) (n - k)
  have d1 := Nat.digit_sum_le 2 n
  have d2 := Nat.digit_sum_le 2 k
  have d3 := Nat.digit_sum_le 2 (n - k)
  simp only [Nat.add_one_sub_one, one_mul] at h1 h2 h3
  omega

end Mathlab.Erdos700
