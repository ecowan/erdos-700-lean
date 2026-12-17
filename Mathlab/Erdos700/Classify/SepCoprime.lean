module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs

@[expose] public section

/-!
# `m(U) ≡ 1 (mod l r)`, hence coprime to `d = l^a r`

Step PA3 of `targets/erdos/700-classify/TARGET.md` (P1 Theorem P1 (a)).
-/

namespace Mathlab.Erdos700

/-- `sepNum l r G U` is coprime to `l^a r`.

Proof sketch: `Nat.Coprime.mul_right` and `Nat.Coprime.pow_right` reduce to coprimality with
`l` and with `r`.
* mod `l`: every exponent `G * r.totient * i` (`i ≥ 1`) and `sepB r G + G * u` is `≥ 1`, so
  `sepNum ≡ 1 (mod l)` and `l ∤ sepNum`.
* mod `r`: `Nat.Coprime l r` (`hl.coprime_iff_not_dvd`), so `l ^ r.totient ≡ 1 [MOD r]`
  (`Nat.ModEq.pow_totient`) and `l ^ (G * r.totient * i) ≡ 1`; hence
  `sepNum ≡ 1 + t + s [MOD r]` with `t = (r - s % r) % r`, so `t + s ≡ 0` and `sepNum ≡ 1`.
  Any common divisor of `sepNum` and `r` then divides `1` (`Nat.Coprime` via
  `Nat.coprime_of_mul_modEq_one` or `(Nat.ModEq.gcd_eq _).trans`). -/
theorem sepNum_coprime {l r G : ℕ} (hl : l.Prime) (hlr : ¬ l ∣ r) (hr : 1 ≤ r) (hG : 1 ≤ G)
    (a : ℕ) (U : Finset ℕ) : Nat.Coprime (sepNum l r G U) (l ^ a * r) := by
  have hB : 1 ≤ sepB r G := by unfold sepB; omega
  set s := sepS l r G U with hs
  set t := (r - s % r) % r with ht
  have hlp : 1 < l := hl.one_lt
  have hlN : Nat.Coprime l (sepNum l r G U) := by
    rw [hl.coprime_iff_not_dvd]
    intro h
    have h1 : l ∣ ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) := by
      apply Finset.dvd_sum
      intro i hi
      have hi1 := (Finset.mem_Icc.mp hi).1
      have : 1 ≤ G * r.totient * i :=
        Nat.mul_pos (Nat.mul_pos hG (Nat.totient_pos.mpr hr)) hi1
      exact dvd_pow_self l (by omega)
    have h2 : l ∣ s := by
      apply Finset.dvd_sum
      intro u _
      exact dvd_pow_self l (by omega)
    have h3 : l ∣ 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) + s := by
      simpa [sepNum] using h
    have h4 : l ∣ 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) :=
      (Nat.dvd_add_left h2).mp h3
    have h5 : l ∣ 1 := (Nat.dvd_add_left h1).mp h4
    exact hl.one_lt.ne' (Nat.dvd_one.mp h5)
  have hcop : Nat.Coprime l r := (hl.coprime_iff_not_dvd).mpr hlr
  have hrN : Nat.Coprime (sepNum l r G U) r := by
    have hpow : ∀ i, l ^ (G * r.totient * i) ≡ 1 [MOD r] := by
      intro i
      have := (Nat.ModEq.pow_totient hcop).pow (G * i)
      rw [one_pow] at this
      rw [show G * r.totient * i = r.totient * (G * i) by ring, pow_mul]
      exact this
    have hsum : ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) ≡ t [MOD r] := by
      have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.Icc 1 t) => (hpow i).symm.symm)
      have h2 : ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) ≡ ∑ i ∈ Finset.Icc 1 t, 1 [MOD r] :=
        Nat.ModEq.sum (fun i _ => hpow i)
      simpa using h2
    have hts : t + s ≡ 0 [MOD r] := by
      rw [ht, Nat.modEq_zero_iff_dvd]
      have hr0 : 0 < r := hr
      have := Nat.mod_lt s hr0
      rcases Nat.eq_zero_or_pos (s % r) with h0 | h0
      · rw [h0]; simp; exact Nat.dvd_of_mod_eq_zero h0
      · rw [Nat.mod_eq_of_lt (by omega : r - s % r < r)]
        have : r - s % r + s = r * (s / r + 1) := by
          have h1 := Nat.div_add_mod s r
          have h2 := Nat.mod_lt s hr0
          rw [Nat.mul_add, mul_one]
          generalize r * (s / r) = q at h1 ⊢
          omega
        rw [this]; exact dvd_mul_right _ _
    have hN : sepNum l r G U ≡ 1 [MOD r] := by
      have : sepNum l r G U = 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) + s := rfl
      rw [this]
      have h1 : 1 + ∑ i ∈ Finset.Icc 1 t, l ^ (G * r.totient * i) + s ≡ 1 + t + s [MOD r] :=
        ((Nat.ModEq.refl 1).add hsum).add (Nat.ModEq.refl s)
      refine h1.trans ?_
      have : 1 + t + s = 1 + (t + s) := by ring
      rw [this]
      simpa using (Nat.ModEq.refl 1).add hts
    have := hN.gcd_eq
    simpa using this
  exact Nat.Coprime.mul_right (Nat.Coprime.pow_right a hlN.symm) hrN

end Mathlab.Erdos700
