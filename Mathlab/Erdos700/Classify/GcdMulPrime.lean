module

public import Mathlib
public import Mathlab.Erdos700.EightQ.LucasMul

@[expose] public section

/-!
# `gcd(dq, C(dq, jq)) = gcd(d, C(dq, jq))` for a prime `q > d`

Step R2 of `targets/erdos/700-classify/TARGET.md` (note.tex Lemma `lem:red`, second paragraph).
-/

namespace Mathlab.Erdos700

/-- For a prime `q > d` and `j ≤ d`, `q ∤ C(dq, jq)`, hence
`gcd(dq, C(dq, jq)) = gcd(d, C(dq, jq))`.

Proof sketch: `choose_mul_prime_modEq hq d j : (d * q).choose (j * q) ≡ d.choose j [MOD q]`.
`d.choose j` is positive and divides `d !` (`Nat.choose_mul_factorial_mul_factorial`), and
`q ∤ d !` since `d < q` (`Nat.Prime.dvd_factorial : p ∣ n ! ↔ p ≤ n`). So `q` is coprime to
`C(dq, jq)` and `Nat.Coprime.gcd_mul_right_cancel` (or `Nat.Coprime.gcd_mul_left_cancel`)
removes the factor `q`. -/
theorem gcd_mul_prime_choose_mul {d q j : ℕ} (hq : q.Prime) (hdq : d < q) (hj : j ≤ d) :
    Nat.gcd (d * q) ((d * q).choose (j * q)) = Nat.gcd d ((d * q).choose (j * q)) := by
  have hnd : ¬ q ∣ (d * q).choose (j * q) := by
    intro h'
    have h2 : q ∣ d.choose j := ((choose_mul_prime_modEq hq d j).dvd_iff dvd_rfl).1 h'
    have h3 : d.choose j ∣ d.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hj
      exact Dvd.intro (j.factorial * (d - j).factorial) (by rw [← this]; ring)
    have h4 : q ∣ d.factorial := h2.trans h3
    have := (hq.dvd_factorial).1 h4
    omega
  rw [Nat.Coprime.gcd_mul_right_cancel _ ((hq.coprime_iff_not_dvd).2 hnd)]

end Mathlab.Erdos700
