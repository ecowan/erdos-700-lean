module

public import Mathlib
public import Mathlab.Erdos700.Classify.Legendre

@[expose] public section

/-!
# Shift invariance of the carry count

Tool T2 (Lemma S) of `targets/erdos/700-classify/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `v_l(C(l^a n, l^a k)) = v_l(C(n, k))`.

Proof sketch: induction on `a`, reducing to `a = 1` (`pow_succ`, `mul_assoc`). For `a = 1`:
if `n < k` both binomials are `0` (`Nat.choose_eq_zero_of_lt`). Otherwise apply
`sub_one_mul_padicValNat_choose_add_digits` to both sides, with `l * n - l * k = l * (n - k)`
(`Nat.mul_sub`) and `(Nat.digits l (l * x)).sum = (Nat.digits l x).sum`
(`Nat.digits_base_mul` for `x > 0`, `simp` for `x = 0`), and cancel `l - 1 > 0`. -/
theorem padicValNat_choose_pow_mul {l : ℕ} (hl : l.Prime) (a n k : ℕ) :
    padicValNat l ((l ^ a * n).choose (l ^ a * k)) = padicValNat l (n.choose k) := by
  have hl1 : 1 < l := hl.one_lt
  have hds : ∀ x : ℕ, (Nat.digits l (l * x)).sum = (Nat.digits l x).sum := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.digits_base_mul hl1 hx]
      simp
  have h1 : ∀ n k : ℕ, padicValNat l ((l * n).choose (l * k)) = padicValNat l (n.choose k) := by
    intro n k
    by_cases hkn : k ≤ n
    · have hk' : l * k ≤ l * n := Nat.mul_le_mul_left _ hkn
      have e1 := sub_one_mul_padicValNat_choose_add_digits hl hk'
      have e2 := sub_one_mul_padicValNat_choose_add_digits hl hkn
      rw [← Nat.mul_sub, hds, hds, hds] at e1
      have hpos : 0 < l - 1 := by omega
      have : (l - 1) * padicValNat l ((l * n).choose (l * k)) =
          (l - 1) * padicValNat l (n.choose k) := by omega
      exact Nat.eq_of_mul_eq_mul_left hpos this
    · have : n < k := by omega
      have : l * n < l * k := Nat.mul_lt_mul_of_pos_left this (by omega)
      rw [Nat.choose_eq_zero_of_lt this, Nat.choose_eq_zero_of_lt (by omega)]
  induction a generalizing n k with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, mul_assoc, h1, ih]

end Mathlab.Erdos700
