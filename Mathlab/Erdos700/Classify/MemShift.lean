module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Shift

@[expose] public section

/-!
# Membership in `L d` through a shifted witness

Tool T4 of `targets/erdos/700-classify/TARGET.md` (P1 Corollary 3, P2 Theorem 5 "direct
version", P3 Corollary 5.2 "direct check").
-/

namespace Mathlab.Erdos700

/-- If `d = l^b r` and `v_l(C(rm, tm)) < v_l(d)` for some `1 ≤ t < r`, then every `m > d`
coprime to `d` is in `L d`, with witness `j = l^b t`.

Proof sketch: `l ∣ d` because otherwise `padicValNat l d = 0` (`padicValNat.eq_zero_of_not_dvd`)
contradicts `hv`. Take `j = l ^ b * t`: `1 ≤ j` (`Nat.pos_of_ne_zero`, `hl.pos`), `j < d`
(`Nat.mul_lt_mul_of_pos_left`), and
`(l^b * r * m).choose (l^b * t * m) = (l^b * (r * m)).choose (l^b * (t * m))` by `mul_assoc`,
whose valuation is `padicValNat l ((r * m).choose (t * m))` by `padicValNat_choose_pow_mul`. -/
theorem mem_L_of_shift {l b r t m d : ℕ} (hl : l.Prime) (hd : d = l ^ b * r) (ht1 : 1 ≤ t)
    (htr : t < r) (hv : padicValNat l ((r * m).choose (t * m)) < padicValNat l d)
    (hdm : d < m) (hc : Nat.Coprime m d) : m ∈ L d := by
  have hpos : 0 < padicValNat l d := lt_of_le_of_lt (Nat.zero_le _) hv
  have hld : l ∣ d := by rw [Nat.padicValNat_def] at hpos; exact dvd_of_one_le_multiplicity hpos
  have hlp : 0 < l ^ b := pow_pos hl.pos _
  have hr : 0 < r := by omega
  refine ⟨hdm, hc, l, hl, hld, l ^ b * t, ?_, ?_, ?_⟩
  · exact Nat.mul_pos hlp ht1
  · rw [hd]; exact Nat.mul_lt_mul_of_pos_left htr hlp
  · have : d * m = l ^ b * (r * m) := by rw [hd]; ring
    have h2 : l ^ b * t * m = l ^ b * (t * m) := by ring
    rw [this, h2, padicValNat_choose_pow_mul hl]
    exact hv

end Mathlab.Erdos700
