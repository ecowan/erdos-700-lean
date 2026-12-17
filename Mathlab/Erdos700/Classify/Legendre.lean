module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat

@[expose] public section

/-!
# Legendre/Kummer at a general prime, subtraction-free

Tool T1 of `targets/erdos/700-classify/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `(p-1) v_p(C(n,k)) + s_p(n) = s_p(k) + s_p(n-k)` for `k ≤ n`.

Proof sketch: verbatim `EightQ/Kummer2.lean` (`padicValNat_two_choose_add_digits`) with
`haveI := Fact.mk hp`: `sub_one_mul_padicValNat_factorial`, `Nat.digit_sum_le`,
`Nat.choose_mul_factorial_mul_factorial`, `padicValNat.mul`, then linear arithmetic
(multiply out `(p - 1) * _`; `p - 1` is a truncated subtraction, set `c := p - 1` first). -/
theorem sub_one_mul_padicValNat_choose_add_digits {p n k : ℕ} (hp : p.Prime) (h : k ≤ n) :
    (p - 1) * padicValNat p (n.choose k) + (Nat.digits p n).sum =
      (Nat.digits p k).sum + (Nat.digits p (n - k)).sum := by
  have := Fact.mk hp
  have hc : n.choose k ≠ 0 := (Nat.choose_pos h).ne'
  have hk : (Nat.factorial k) ≠ 0 := Nat.factorial_ne_zero k
  have hnk : (Nat.factorial (n - k)) ≠ 0 := Nat.factorial_ne_zero _
  have hmul : padicValNat p (Nat.factorial n) =
      padicValNat p (n.choose k) + padicValNat p (Nat.factorial k) +
        padicValNat p (Nat.factorial (n - k)) := by
    rw [← Nat.choose_mul_factorial_mul_factorial h,
      pv_mul (mul_ne_zero hc hk) hnk, pv_mul hc hk]
  have h1 := pv_sub_one_mul_factorial (p := p) n
  have h2 := pv_sub_one_mul_factorial (p := p) k
  have h3 := pv_sub_one_mul_factorial (p := p) (n - k)
  have d1 := Nat.digit_sum_le p n
  have d2 := Nat.digit_sum_le p k
  have d3 := Nat.digit_sum_le p (n - k)
  generalize p - 1 = c at *
  rw [hmul] at h1
  simp only [mul_add] at h1
  omega

end Mathlab.Erdos700
