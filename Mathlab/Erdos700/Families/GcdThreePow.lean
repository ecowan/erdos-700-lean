module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat

@[expose] public section

/-!
# `gcd(3^a, c) = 3^min(a, v₃(c))`

Step 6 of `research/erdos-700-reprove-9q/reprove.md`; the `k = jq` bullet of
`targets/erdos/700-families/TARGET.md` (`gcd = 3^min(2, v₃)`).
-/

namespace Mathlab.Erdos700

/-- `gcd(3^a, c) = 3 ^ min a (v₃ c)` for `c ≠ 0`.

Proof sketch: copy `gcd_two_pow` from `Mathlab/Erdos700/EightQ/GcdTwoPow.lean` (do not edit
that file) with `2 ↦ 3`, `Nat.prime_two ↦ Nat.prime_three`, and
`haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩`. Names: `Nat.dvd_antisymm`,
`Nat.dvd_prime_pow : p.Prime → (i ∣ p ^ m ↔ ∃ k ≤ m, i = p ^ k)`,
`padicValNat_dvd_iff_le : a ≠ 0 → (p ^ n ∣ a ↔ n ≤ padicValNat p a)`,
`pow_padicValNat_dvd : p ^ padicValNat p n ∣ n`, `Nat.dvd_gcd`, `pow_dvd_pow`. -/
theorem gcd_three_pow (a : ℕ) {c : ℕ} (hc : c ≠ 0) :
    Nat.gcd (3 ^ a) c = 3 ^ min a (padicValNat 3 c) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply Nat.dvd_antisymm
  · obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Nat.gcd_dvd_left (3 ^ a) c)
    rw [hgi]
    have h2 : 3 ^ i ∣ c := hgi ▸ Nat.gcd_dvd_right (3 ^ a) c
    have := (pv_dvd_iff_le hc).1 h2
    exact pow_dvd_pow 3 (le_min hi this)
  · exact Nat.dvd_gcd (pow_dvd_pow 3 (min_le_left _ _))
      ((pow_dvd_pow 3 (min_le_right _ _)).trans pv_pow_dvd)

end Mathlab.Erdos700
