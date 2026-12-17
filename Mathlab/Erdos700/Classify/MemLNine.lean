module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.AbsorbVal
public import Mathlab.Erdos700.Families.Values

@[expose] public section

/-!
# `L 9` as a ternary digit-sum condition

Step 9a of `targets/erdos/700-classify/TARGET.md` (P3 §3, REPROVE-thin S8, first half).
-/

namespace Mathlab.Erdos700

/-- `m ∈ L 9 ↔ m > 9`, `3 ∤ m`, and `s₃(2m) < 4`.

Proof sketch: `Nat.Coprime m 9 ↔ ¬ 3 ∣ m` (`9 = 3 ^ 2`, `Nat.Coprime.pow_right`,
`Nat.Prime.coprime_iff_not_dvd`). The only prime `l ∣ 9` is `3`; `padicValNat 3 9 = 2`.
`j ∈ {1, …, 8}` (`interval_cases j`):
* `3 ∤ j`: `padicValNat_le_padicValNat_choose_mul` gives `2 ≤ v`, not a witness;
* `j = 3`: `two_mul_padicValNat_three_choose_nine_three m : 2 * v₃(C(9m, 3m)) = s₃(2m)`
  (in `Families/Values.lean`), so `v < 2 ↔ s₃(2m) < 4`;
* `j = 6`: `Nat.choose_symm_of_eq_add` (`9m = 6m + 3m`) reduces to `j = 3`. -/
theorem mem_L_nine_iff (m : ℕ) :
    m ∈ L 9 ↔ 9 < m ∧ ¬ 3 ∣ m ∧ (Nat.digits 3 (2 * m)).sum < 4 := by
  have hv9 : padicValNat 3 9 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, pv_prime_pow]
  have hcopiff : Nat.Coprime m 9 ↔ ¬ 3 ∣ m := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by norm_num),
      Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  have h3 := two_mul_padicValNat_three_choose_nine_three m
  have h6 : (9 * m).choose (6 * m) = (9 * m).choose (3 * m) :=
    Nat.choose_symm_of_eq_add (by omega)
  constructor
  · rintro ⟨hm9, hcop, l, hl, hld, j, hj1, hj9, hlt⟩
    have hl3 : l = 3 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).1
      (hl.dvd_of_dvd_pow (n := 2) (by norm_num; exact hld))
    subst hl3
    have hmo := hcopiff.1 hcop
    rw [hv9] at hlt
    refine ⟨hm9, hmo, ?_⟩
    have key : ∀ j, 1 ≤ j → j < 9 → ¬ 3 ∣ j →
        2 ≤ padicValNat 3 ((9 * m).choose (j * m)) := fun j h1 h2 h3 => by
      have := padicValNat_le_padicValNat_choose_mul (l := 3) (d := 9) (j := j) (m := m)
        Nat.prime_three h3 hmo (by norm_num) h2.le
      rw [hv9] at this; exact this
    interval_cases j
    · have := key 1 (by norm_num) (by norm_num) (by norm_num); omega
    · have := key 2 (by norm_num) (by norm_num) (by norm_num); omega
    · omega
    · have := key 4 (by norm_num) (by norm_num) (by norm_num); omega
    · have := key 5 (by norm_num) (by norm_num) (by norm_num); omega
    · rw [h6] at hlt; omega
    · have := key 7 (by norm_num) (by norm_num) (by norm_num); omega
    · have := key 8 (by norm_num) (by norm_num) (by norm_num); omega
  · rintro ⟨hm9, hmo, hs⟩
    refine ⟨hm9, hcopiff.2 hmo, 3, Nat.prime_three, by norm_num, 3, by norm_num, by norm_num, ?_⟩
    rw [hv9]; omega

end Mathlab.Erdos700
