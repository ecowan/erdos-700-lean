module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.AbsorbVal
public import Mathlab.Erdos700.EightQ.Values

@[expose] public section

/-!
# `L 4 = ∅`

Step E2 of `targets/erdos/700-classify/TARGET.md` (P3 §1, REPROVE-thin S6).
-/

namespace Mathlab.Erdos700

/-- `L 4 = ∅`.

Proof sketch: let `m ∈ L 4`: `4 < m`, `m` odd (from `Nat.Coprime m 4`), `l ∣ 4` prime so `l = 2`
(`(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow (n := 2) _)`),
`padicValNat 2 4 = 2` (`padicValNat.prime_pow` on `2 ^ 2`), and `j ∈ {1, 2, 3}`
(`interval_cases j`). For `j = 1, 3`: `padicValNat_le_padicValNat_choose_mul` gives `2 ≤ v`.
For `j = 2`: `padicValNat_two_choose_four_two m : v₂(C(4m, 2m)) = s₂(m)` and
`two_le_digits_two_sum_of_odd : Odd x → 1 < x → 2 ≤ s₂(x)` (both in `EightQ`). -/
theorem L_four_eq_empty : L 4 = ∅ := by
  ext m
  simp only [L, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm4, hcop, l, hl, hld, j, hj1, hj4, hlt⟩
  have hl2 : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1
    (hl.dvd_of_dvd_pow (n := 2) (by norm_num; exact hld))
  subst hl2
  have hv4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pv_prime_pow]
  have hmo : ¬ 2 ∣ m := by
    intro h
    have := Nat.Coprime.coprime_dvd_left h hcop
    norm_num at this
  rw [hv4] at hlt
  interval_cases j
  · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 4) (j := 1) (m := m)
      Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
    rw [hv4] at this; omega
  · have h := padicValNat_two_choose_four_two m
    have h2 := two_le_digits_two_sum_of_odd (Nat.odd_iff.2 (by omega)) (by omega : 1 < m)
    rw [h] at hlt
    omega
  · have := padicValNat_le_padicValNat_choose_mul (l := 2) (d := 4) (j := 3) (m := m)
      Nat.prime_two (by norm_num) hmo (by norm_num) (by norm_num)
    rw [hv4] at this; omega

end Mathlab.Erdos700
