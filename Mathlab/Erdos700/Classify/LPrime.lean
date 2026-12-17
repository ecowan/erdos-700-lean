module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.AbsorbVal

@[expose] public section

/-!
# `L p = ∅` for `p` prime

Step E1 of `targets/erdos/700-classify/TARGET.md` (P3 §1, REPROVE-thin S6).
-/

namespace Mathlab.Erdos700

/-- `L p = ∅` for a prime `p`.

Proof sketch: `Set.eq_empty_iff_forall_notMem`; unpack `m ∈ L p` as
`⟨hpm, hcop, l, hl, hlp, j, hj1, hjp, hlt⟩`. `(Nat.prime_dvd_prime_iff_eq hl hp).1 hlp` gives
`l = p`. `¬ p ∣ j` since `0 < j < p` (`Nat.le_of_dvd`), `¬ p ∣ m` from `hcop`
(`Nat.Coprime.symm`, `Nat.Prime.coprime_iff_not_dvd`). Then
`padicValNat_le_padicValNat_choose_mul` contradicts `hlt`. -/
theorem L_prime_eq_empty {p : ℕ} (hp : p.Prime) : L p = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro m ⟨hpm, hcop, l, hl, hlp, j, hj1, hjp, hlt⟩
  have hlp' : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).1 hlp
  subst hlp'
  have hj : ¬ l ∣ j := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hm : ¬ l ∣ m := by
    rw [← hl.coprime_iff_not_dvd]
    exact hcop.symm
  have := padicValNat_le_padicValNat_choose_mul hl hj hm (by omega) hjp.le
  omega

end Mathlab.Erdos700
