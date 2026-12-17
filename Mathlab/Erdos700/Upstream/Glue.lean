module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.Classify
public import Mathlab.Erdos700.Upstream.Defs

@[expose] public section

/-!
# Glue between `Mathlab/Erdos700/Classify.lean` and the upstream-style statements

Everything here follows from the locked theorems `reduction_general`, `mem_L_iff` and from
unfolding definitions.
-/

namespace Mathlab.Erdos700.Upstream

/-- The upstream `L` is the locked `Mathlab.Erdos700.L`. -/
theorem L_eq (d : ℕ) : L d = Mathlab.Erdos700.L d := rfl

/-- The right-hand side of the reduction, as a `Finset.inf'` and as an `sInf`. -/
theorem inf'_eq_sInf (d q : ℕ) (hne : (Finset.Icc 1 (d / 2)).Nonempty) :
    (Finset.Icc 1 (d / 2)).inf' hne (fun j => Nat.gcd d ((d * q).choose (j * q))) =
      sInf {m | ∃ j, 1 ≤ j ∧ j ≤ d / 2 ∧ m = Nat.gcd d ((d * q).choose (j * q))} := by
  obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun j => Nat.gcd d ((d * q).choose (j * q)))
  rw [Finset.mem_Icc] at hj₀
  symm
  refine sInf_eq_of_mem_of_le ⟨j₀, hj₀.1, hj₀.2, hj₀eq⟩ ?_
  rintro x ⟨j, hj1, hj2, rfl⟩
  exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hj1, hj2⟩)

theorem f_mul_prime_eq_inf' {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) :
    f (d * q) = (Finset.Icc 1 (d / 2)).inf'
      (Finset.nonempty_Icc.2 (Nat.div_pos hd (by norm_num)))
      (fun j => Nat.gcd d ((d * q).choose (j * q))) :=
  reduction_general d q hd hq hdq

theorem f_mul_prime_eq_sInf {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) :
    f (d * q) = sInf {m | ∃ j, 1 ≤ j ∧ j ≤ d / 2 ∧ m = Nat.gcd d ((d * q).choose (j * q))} := by
  rw [f_mul_prime_eq_inf' hd hq hdq, inf'_eq_sInf]

theorem f_mul_prime_le {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) : f (d * q) ≤ d := by
  rw [f_mul_prime_eq_inf' hd hq hdq]
  have h2 : 1 ≤ d / 2 := Nat.div_pos hd (by norm_num)
  refine (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨le_rfl, h2⟩)).trans ?_
  exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)

theorem f_mul_prime_lt_iff {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q) :
    f (d * q) < d ↔ q ∈ L d := by
  have hd0 : d ≠ 0 := by omega
  rw [f_mul_prime_eq_inf' hd hq hdq, L_eq, mem_L_iff]
  constructor
  · intro h
    obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.nonempty_Icc.2 (Nat.div_pos hd (by norm_num)))
      (fun j => Nat.gcd d ((d * q).choose (j * q)))
    rw [Finset.mem_Icc] at hj₀
    rw [hj₀eq] at h
    have hjd : j₀ < d := lt_of_le_of_lt hj₀.2 (Nat.div_lt_self (by omega) (by norm_num))
    have hC0 : (d * q).choose (j₀ * q) ≠ 0 :=
      (Nat.choose_pos (Nat.mul_le_mul_right q hjd.le)).ne'
    have hnd : ¬ d ∣ (d * q).choose (j₀ * q) := fun hdvd => by
      rw [Nat.gcd_eq_left hdvd] at h
      exact lt_irrefl _ h
    rw [← Nat.factorization_le_iff_dvd hd0 hC0, Finsupp.le_def, not_forall] at hnd
    obtain ⟨l, hl⟩ := hnd
    rw [not_le] at hl
    have hlmem : l ∈ d.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors hlmem
    refine ⟨hdq, (hq.coprime_iff_not_dvd.2 fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)), l, hlp, Nat.dvd_of_mem_primeFactors hlmem,
      j₀, hj₀.1, hjd, ?_⟩
    rwa [Nat.factorization_def _ hlp, Nat.factorization_def _ hlp, ← Nat.padicValNat_def,
      ← Nat.padicValNat_def] at hl
  · rintro ⟨-, -, l, hlp, -, j, hj1, hjd, hv⟩
    have := Fact.mk hlp
    have key : ∀ j', 1 ≤ j' → j' ≤ d / 2 →
        (d * q).choose (j' * q) = (d * q).choose (j * q) →
        (Finset.Icc 1 (d / 2)).inf' (Finset.nonempty_Icc.2 (Nat.div_pos hd (by norm_num)))
          (fun j => Nat.gcd d ((d * q).choose (j * q))) < d := by
      intro j' h1 h2 hC
      refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_Icc.2 ⟨h1, h2⟩)) ?_
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) ?_
      intro hg
      have hdvd : d ∣ (d * q).choose (j * q) := by
        rw [← hC]
        exact Nat.gcd_eq_left_iff_dvd.1 hg
      have hC0 : (d * q).choose (j * q) ≠ 0 :=
        (Nat.choose_pos (Nat.mul_le_mul_right q hjd.le)).ne'
      have := (pv_dvd_iff_le hC0).1
        ((pv_pow_dvd (p := l) (n := d)).trans hdvd)
      omega
    by_cases hj : j ≤ d / 2
    · exact key j hj1 hj rfl
    · refine key (d - j) (by omega) (by omega) ?_
      rw [Nat.sub_mul]
      exact Nat.choose_symm (Nat.mul_le_mul_right q hjd.le)

/-- The count in `L_poly`, as a `Set.ncard`. -/
theorem ncard_L_inter_Icc (d x : ℕ) [DecidablePred (· ∈ Mathlab.Erdos700.L d)] :
    (L d ∩ Set.Icc 1 x).ncard =
      ((Finset.Icc 1 x).filter (· ∈ Mathlab.Erdos700.L d)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [L_eq, and_comm]

end Mathlab.Erdos700.Upstream
