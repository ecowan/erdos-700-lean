module

public import Mathlib
public import Mathlab.Erdos700.EightQ.Values
public import Mathlab.Erdos700.Families.Kummer3
public import Mathlab.Erdos700.Families.DigitSum3Mul
public import Mathlab.Erdos700.Families.DigitSum3Even
public import Mathlab.Erdos700.Families.DigitSum3EqTwo
public import Mathlab.Erdos700.Families.GcdThreePow

@[expose] public section

/-!
# The values `gcd(9q, C(9q,k))`

Glue between the leaf lemmas and the locked theorems in `Mathlab/Erdos700/Families.lean`.
No `sorry` here: everything is derived from the leaf files and the proved `8q` development
(`dvd_choose_of_dvd_of_coprime`, `choose_mul_prime_modEq`, `prime_le_gcd_choose`,
`sInf_eq_of_mem_of_le`).
-/

namespace Mathlab.Erdos700

/-- A prime `q > 9` does not divide `C(9,3) = 84`. -/
theorem not_dvd_choose_nine_three {q : ℕ} (hq : q.Prime) (h9 : 9 < q) :
    ¬ q ∣ Nat.choose 9 3 := by
  have e : Nat.choose 9 3 = 2 * 2 * 3 * 7 := by decide
  rw [e]
  intro h
  have h2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h7 : ¬ q ∣ 7 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  rcases hq.dvd_mul.1 h with h | h
  · rcases hq.dvd_mul.1 h with h | h
    · rcases hq.dvd_mul.1 h with h | h
      · exact h2 h
      · exact h2 h
    · exact h3 h
  · exact h7 h

/-- Step 3: if `3 ∤ k` then `9 ≤ gcd(9q, C(9q,k))`. -/
theorem nine_le_gcd_nine_of_not_three_dvd {q k : ℕ} (hq : q.Prime) (hk : ¬ 3 ∣ k) :
    9 ≤ Nat.gcd (9 * q) ((9 * q).choose k) := by
  have hcop : Nat.Coprime 9 k := by
    have : Nat.Coprime 3 k := (Nat.prime_three.coprime_iff_not_dvd).2 hk
    simpa using this.pow_left 2
  have h1 : 9 ∣ (9 * q).choose k := dvd_choose_of_dvd_of_coprime (Dvd.intro _ rfl) hcop
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by norm_num) hq.pos))
    (Nat.dvd_gcd (Dvd.intro _ rfl) h1)

/-- Step 5: `2 * v₃(C(9q,3q)) = s₃(2q)`. -/
theorem two_mul_padicValNat_three_choose_nine_three (q : ℕ) :
    2 * padicValNat 3 ((9 * q).choose (3 * q)) = (Nat.digits 3 (2 * q)).sum := by
  have h := two_mul_padicValNat_three_choose_add_digits (n := 9 * q) (k := 3 * q) (by omega)
  have e1 : 9 * q - 3 * q = 3 * (2 * q) := by omega
  have d9 : (Nat.digits 3 (9 * q)).sum = (Nat.digits 3 q).sum := by
    rw [show 9 * q = 3 * (3 * q) by ring]; simp only [digits_three_sum_three_mul]
  rw [e1, d9, digits_three_sum_three_mul, digits_three_sum_three_mul] at h
  omega

/-- Steps 4 and 6: `gcd(9q, C(9q,3q)) = 3^min(2, v₃(C(9q,3q)))`. -/
theorem gcd_nine_three {q : ℕ} (hq : q.Prime) (h9 : 9 < q) :
    Nat.gcd (9 * q) ((9 * q).choose (3 * q)) =
      3 ^ min 2 (padicValNat 3 ((9 * q).choose (3 * q))) := by
  have hnd : ¬ q ∣ (9 * q).choose (3 * q) := fun h' =>
    not_dvd_choose_nine_three hq h9 (((choose_mul_prime_modEq hq 9 3).dvd_iff dvd_rfl).1 h')
  rw [Nat.Coprime.gcd_mul_right_cancel _ ((hq.coprime_iff_not_dvd).2 hnd)]
  exact gcd_three_pow 2 (Nat.choose_pos (by omega)).ne'

/-- Steps 6 and 8: the value at `k = 3q` is `3` if `2q = 3^i + 1` and `9` otherwise. -/
theorem gcd_nine_three_cases {q : ℕ} (hq : q.Prime) (h9 : 9 < q) :
    ((∃ i : ℕ, 2 * q = 3 ^ i + 1) ∧ Nat.gcd (9 * q) ((9 * q).choose (3 * q)) = 3) ∨
      ((¬ ∃ i : ℕ, 2 * q = 3 ^ i + 1) ∧ Nat.gcd (9 * q) ((9 * q).choose (3 * q)) = 9) := by
  have hv := two_mul_padicValNat_three_choose_nine_three q
  have h2 := two_le_digits_three_sum_of_even (m := 2 * q) (even_two_mul q) (by omega)
  have h3q : ¬ 3 ∣ q := fun h => by
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h with rfl
    omega
  have h32q : ¬ 3 ∣ 2 * q := fun h => by
    rcases Nat.prime_three.dvd_mul.1 h with h | h
    · omega
    · exact h3q h
  have hiff := digits_three_sum_eq_two_iff h32q
  rw [gcd_nine_three hq h9]
  by_cases hs : (Nat.digits 3 (2 * q)).sum = 2
  · left
    refine ⟨hiff.1 hs, ?_⟩
    rw [show padicValNat 3 ((9 * q).choose (3 * q)) = 1 by omega]; norm_num
  · right
    refine ⟨fun h => hs (hiff.2 h), ?_⟩
    rw [min_eq_left (by omega)]; norm_num

/-- Classification of all values for `n = 9q`: each is `≥ 9`, or equals `3` and then
`2q = 3^i + 1`. -/
theorem gcd_nine_class {q : ℕ} (hq : q.Prime) (h9 : 9 < q) {k : ℕ} (hk1 : 1 < k)
    (hk2 : k ≤ 9 * q / 2) :
    9 ≤ Nat.gcd (9 * q) ((9 * q).choose k) ∨
      (Nat.gcd (9 * q) ((9 * q).choose k) = 3 ∧ ∃ i : ℕ, 2 * q = 3 ^ i + 1) := by
  have h3q : ¬ 3 ∣ q := fun h => by
    rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h with rfl
    omega
  by_cases hdvd : q ∣ k
  · obtain ⟨j, rfl⟩ := hdvd
    have hj4 : j ≤ 4 := by
      by_contra hj
      have : q * 5 ≤ q * j := Nat.mul_le_mul_left q (by omega)
      omega
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · exact h
    have hcop : ∀ j : ℕ, ¬ 3 ∣ j → ¬ 3 ∣ q * j := fun j hj h => by
      rcases Nat.prime_three.dvd_mul.1 h with h | h
      · exact h3q h
      · exact hj h
    interval_cases j
    · left; exact nine_le_gcd_nine_of_not_three_dvd hq (hcop 1 (by decide))
    · left; exact nine_le_gcd_nine_of_not_three_dvd hq (hcop 2 (by decide))
    · rw [mul_comm q 3]
      rcases gcd_nine_three_cases hq h9 with ⟨hf, hv⟩ | ⟨-, hv⟩
      · right; exact ⟨hv, hf⟩
      · left; omega
    · left; exact nine_le_gcd_nine_of_not_three_dvd hq (hcop 4 (by decide))
  · left
    exact le_trans (by omega) (prime_le_gcd_choose hq (by norm_num) hdvd)

/-! ### The minimum for `n = 9q` (step 7) -/

/-- `f(9q) = 3` iff `2q = 3^i + 1`. -/
theorem sInf_nine_eq_three_iff {q : ℕ} (hq : q.Prime) (h9 : 9 < q) :
    sInf {m : ℕ | ∃ k, 1 < k ∧ k ≤ 9 * q / 2 ∧ m = Nat.gcd (9 * q) ((9 * q).choose k)} = 3 ↔
      ∃ i : ℕ, 2 * q = 3 ^ i + 1 := by
  constructor
  · intro h
    have hmem := Nat.sInf_mem (s := {m : ℕ | ∃ k, 1 < k ∧ k ≤ 9 * q / 2 ∧
      m = Nat.gcd (9 * q) ((9 * q).choose k)})
      ⟨_, 3 * q, by omega, by omega, rfl⟩
    rw [h] at hmem
    obtain ⟨k, hk1, hk2, hk⟩ := hmem
    rcases gcd_nine_class hq h9 hk1 hk2 with h' | ⟨-, h'⟩
    · omega
    · exact h'
  · intro h
    refine sInf_eq_of_mem_of_le ?_ ?_
    · rcases gcd_nine_three_cases hq h9 with ⟨-, hv⟩ | ⟨hf, -⟩
      · exact ⟨3 * q, by omega, by omega, hv.symm⟩
      · exact absurd h hf
    · rintro x ⟨k, hk1, hk2, rfl⟩
      rcases gcd_nine_class hq h9 hk1 hk2 with h' | ⟨h', -⟩ <;> omega

/-- `f(9q) = 9` when `2q` is not of the form `3^i + 1`. -/
theorem sInf_nine_eq_nine_of_not {q : ℕ} (hq : q.Prime) (h9 : 9 < q)
    (hf : ¬ ∃ i : ℕ, 2 * q = 3 ^ i + 1) :
    sInf {m : ℕ | ∃ k, 1 < k ∧ k ≤ 9 * q / 2 ∧ m = Nat.gcd (9 * q) ((9 * q).choose k)} = 9 := by
  refine sInf_eq_of_mem_of_le ?_ ?_
  · rcases gcd_nine_three_cases hq h9 with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h hf
    · exact ⟨3 * q, by omega, by omega, hv.symm⟩
  · rintro x ⟨k, hk1, hk2, rfl⟩
    rcases gcd_nine_class hq h9 hk1 hk2 with h' | ⟨-, h'⟩
    · exact h'
    · exact absurd h' hf

end Mathlab.Erdos700
