module

public import Mathlib

@[expose] public section

/-!
# Absorption: a divisor of `n` coprime to `k` divides `C(n,k)`

Carries steps 1 and 3 of `targets/erdos/700-8q/TARGET.md` (both are instances:
`m = q` prime with `q ∤ k`, and `m = 8` or `4` with `k` odd).
-/

namespace Mathlab.Erdos700

/-- If `m ∣ n` and `m` is coprime to `k`, then `m ∣ C(n,k)`.

Proof sketch: `k = 0` forces `m = 1`. Otherwise write `n = n' + 1`, `k = k' + 1`;
`Nat.add_one_mul_choose_eq n' k' : (n' + 1) * n'.choose k' = (n' + 1).choose (k' + 1) * (k' + 1)`
shows `m ∣ C(n,k) * k`, and `Nat.Coprime.dvd_of_dvd_mul_right : k.Coprime n → k ∣ m * n → k ∣ m`
finishes. (`n = 0`, `k > 0`: `C(0,k) = 0`.) -/
theorem dvd_choose_of_dvd_of_coprime {m n k : ℕ} (hmn : m ∣ n) (hk : Nat.Coprime m k) :
    m ∣ n.choose k := by
  cases k with
  | zero =>
    have : m = 1 := by simpa using hk
    simp [this]
  | succ k' =>
    cases n with
    | zero => simp
    | succ n' =>
      have h1 : m ∣ (n' + 1).choose (k' + 1) * (k' + 1) := by
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_of_dvd_left hmn _
      exact Nat.Coprime.dvd_of_dvd_mul_right hk h1

end Mathlab.Erdos700
