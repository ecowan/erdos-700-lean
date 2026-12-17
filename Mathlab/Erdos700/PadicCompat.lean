module

public import Mathlib

@[expose] public section

/-!
# Compatibility lemmas for `padicValNat`

In Mathlib v4.37.0 the API for `padicValNat` was deprecated in favour of `Nat.multiplicity`,
related by `Nat.padicValNat_def : padicValNat p n = multiplicity p n`. The lemmas below restate the
few pre-v4.37.0 facts about `padicValNat` that this development uses, each proved from the
new API through `Nat.padicValNat_def`.
-/

namespace Mathlab.Erdos700

theorem pv_mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb

theorem pv_sub_one_mul_factorial {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum := by
  simp only [Nat.padicValNat_def]; exact Nat.Prime.sub_one_mul_multiplicity_factorial hp.out

theorem pv_dvd_iff_le {p a n : ℕ} [Fact p.Prime] (ha : a ≠ 0) :
    p ^ n ∣ a ↔ n ≤ padicValNat p a := by
  rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le ha

theorem pv_pow_dvd {p n : ℕ} : p ^ padicValNat p n ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n

theorem pv_prime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) : padicValNat p (p ^ n) = n := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_prime_pow n

theorem pv_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h

end Mathlab.Erdos700
