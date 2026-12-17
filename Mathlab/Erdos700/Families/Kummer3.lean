module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat

@[expose] public section

/-!
# Legendre/Kummer at `p = 3`, in subtraction-free form

Carries the `j = 3` bullet of `targets/erdos/700-families/TARGET.md` (Legendre in base 3);
tool (T2) / step 5 of `research/erdos-700-reprove-9q/reprove.md`.
-/

namespace Mathlab.Erdos700

/-- `2 * v₃(C(n,k)) + s₃(n) = s₃(k) + s₃(n-k)` for `k ≤ n`, with `s₃` the base-3 digit sum.

Proof sketch: copy the proved `p = 2` version `padicValNat_two_choose_add_digits` in
`Mathlab/Erdos700/EightQ/Kummer2.lean` (do not edit that file), with
`haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩`. Mathlib names (all checked to exist):
`sub_one_mul_padicValNat_factorial (n) : (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum`,
`Nat.digit_sum_le p n : (p.digits n).sum ≤ n`,
`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k.factorial * (n - k).factorial = n.factorial`,
`padicValNat.mul : a ≠ 0 → b ≠ 0 → padicValNat p (a * b) = padicValNat p a + padicValNat p b`,
then `simp only [Nat.add_one_sub_one] at h1 h2 h3` (so `3 - 1` becomes `2`) and `omega`.
(`sub_one_mul_padicValNat_choose_eq_sub_sum_digits` also exists but has a truncated
subtraction.) -/
theorem two_mul_padicValNat_three_choose_add_digits {n k : ℕ} (h : k ≤ n) :
    2 * padicValNat 3 (n.choose k) + (Nat.digits 3 n).sum =
      (Nat.digits 3 k).sum + (Nat.digits 3 (n - k)).sum := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : n.choose k ≠ 0 := (Nat.choose_pos h).ne'
  have hk : (Nat.factorial k) ≠ 0 := Nat.factorial_ne_zero k
  have hnk : (Nat.factorial (n - k)) ≠ 0 := Nat.factorial_ne_zero _
  have hmul : padicValNat 3 (Nat.factorial n) =
      padicValNat 3 (n.choose k) + padicValNat 3 (Nat.factorial k) + padicValNat 3 ((Nat.factorial (n - k))) := by
    rw [← Nat.choose_mul_factorial_mul_factorial h,
      pv_mul (mul_ne_zero hc hk) hnk, pv_mul hc hk]
  have h1 := pv_sub_one_mul_factorial (p := 3) n
  have h2 := pv_sub_one_mul_factorial (p := 3) k
  have h3 := pv_sub_one_mul_factorial (p := 3) (n - k)
  have d1 := Nat.digit_sum_le 3 n
  have d2 := Nat.digit_sum_le 3 k
  have d3 := Nat.digit_sum_le 3 (n - k)
  simp only [Nat.add_one_sub_one] at h1 h2 h3
  omega

end Mathlab.Erdos700
