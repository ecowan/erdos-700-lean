module

public import Mathlib

@[expose] public section

/-!
# Lucas' theorem on multiples of the prime

Carries step 2 of `targets/erdos/700-8q/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- `C(dq, jq) ≡ C(d, j) (mod q)` for a prime `q`.

Proof sketch: with `haveI := Fact.mk hq`,
`Choose.choose_modEq_choose_mod_mul_choose_div_nat :
  n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p]`
at `n = d * q`, `k = j * q`; then `Nat.mul_mod_left`, `Nat.mul_div_cancel _ hq.pos`,
`Nat.choose_self`/`Nat.choose_zero_right`, `one_mul`. -/
theorem choose_mul_prime_modEq {q : ℕ} (hq : q.Prime) (d j : ℕ) :
    (d * q).choose (j * q) ≡ d.choose j [MOD q] := by
  haveI := Fact.mk hq
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := q) (n := d * q) (k := j * q)
  rw [Nat.mul_mod_left, Nat.mul_mod_left, Nat.mul_div_cancel _ hq.pos,
    Nat.mul_div_cancel _ hq.pos, Nat.choose_zero_right, one_mul] at h
  exact h

end Mathlab.Erdos700
