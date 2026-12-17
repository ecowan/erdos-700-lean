module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat

@[expose] public section

/-!
# `gcd(2^a, c) = 2^min(a, v₂(c))`

Step 2 of `targets/erdos/700-8q/TARGET.md` (the last equality there).
-/

namespace Mathlab.Erdos700

/-- `gcd(2^a, c) = 2 ^ min a (v₂ c)` for `c ≠ 0`.

Proof sketch: `Nat.dvd_antisymm`. `(Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_left _ _)`
writes the gcd as `2^i` with `i ≤ a`; `padicValNat_dvd_iff_le : a ≠ 0 → (p ^ n ∣ a ↔ n ≤ padicValNat p a)`
(root namespace, needs `Fact (Nat.Prime 2)`, available as an instance) bounds `i ≤ v₂ c`;
conversely `Nat.dvd_gcd` with `pow_dvd_pow 2 (min_le_left _ _)` and
`pow_padicValNat_dvd : p ^ padicValNat p n ∣ n`. -/
theorem gcd_two_pow (a : ℕ) {c : ℕ} (hc : c ≠ 0) :
    Nat.gcd (2 ^ a) c = 2 ^ min a (padicValNat 2 c) := by
  apply Nat.dvd_antisymm
  · obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_left (2 ^ a) c)
    rw [hgi]
    have h2 : 2 ^ i ∣ c := hgi ▸ Nat.gcd_dvd_right (2 ^ a) c
    have := (pv_dvd_iff_le hc).1 h2
    exact pow_dvd_pow 2 (le_min hi this)
  · exact Nat.dvd_gcd (pow_dvd_pow 2 (min_le_left _ _))
      ((pow_dvd_pow 2 (min_le_right _ _)).trans pv_pow_dvd)

end Mathlab.Erdos700
