module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.EightQ.Absorb

@[expose] public section

/-!
# Absorption as a valuation bound

Tool T3 (Lemma A) of `targets/erdos/700-classify/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- If `l ∤ j` and `l ∤ m` then `v_l(d) ≤ v_l(C(dm, jm))` (for `1 ≤ d`, `j ≤ d`): such a `j`
is never a witness for `m ∈ L d`.

Proof sketch: `l ^ v_l(d) ∣ d ∣ d * m` (`pow_padicValNat_dvd`) and `l ^ v_l(d)` is coprime to
`j * m` (`Nat.Coprime.pow_left`, `Nat.Prime.coprime_iff_not_dvd`, `Nat.Prime.dvd_mul`), so
`dvd_choose_of_dvd_of_coprime` gives `l ^ v_l(d) ∣ C(dm, jm)`. The binomial is nonzero
(`Nat.choose_pos`, `j * m ≤ d * m`), so `padicValNat_dvd_iff_le` finishes. -/
theorem padicValNat_le_padicValNat_choose_mul {l d j m : ℕ} (hl : l.Prime) (hj : ¬ l ∣ j)
    (hm : ¬ l ∣ m) (hd : 1 ≤ d) (hjd : j ≤ d) :
    padicValNat l d ≤ padicValNat l ((d * m).choose (j * m)) := by
  have := Fact.mk hl
  have hd0 : d ≠ 0 := by omega
  have h1 : l ^ padicValNat l d ∣ d * m := Dvd.dvd.mul_right pv_pow_dvd m
  have h2 : Nat.Coprime (l ^ padicValNat l d) (j * m) := by
    apply Nat.Coprime.pow_left
    rw [hl.coprime_iff_not_dvd]
    intro h
    rcases (Nat.Prime.dvd_mul hl).1 h with h | h <;> contradiction
  have h3 := dvd_choose_of_dvd_of_coprime h1 h2
  have hne : (d * m).choose (j * m) ≠ 0 :=
    (Nat.choose_pos (Nat.mul_le_mul_right m hjd)).ne'
  exact (pv_dvd_iff_le hne).1 h3

end Mathlab.Erdos700
