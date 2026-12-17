module

public import Mathlib
public import Mathlab.Erdos700.EightQ.Absorb
public import Mathlab.Erdos700.EightQ.LucasMul
public import Mathlab.Erdos700.EightQ.Kummer2
public import Mathlab.Erdos700.EightQ.DigitSumDouble
public import Mathlab.Erdos700.EightQ.DigitSumOdd
public import Mathlab.Erdos700.EightQ.DigitSumEqTwo
public import Mathlab.Erdos700.EightQ.GcdTwoPow

@[expose] public section

/-!
# The values `gcd(n, C(n,k))` for `n = 4q, 8q`

Glue between the leaf lemmas and the locked theorems in `Mathlab/Erdos700/EightQ.lean`.
No `sorry` here: everything is derived from the leaf files.
-/

namespace Mathlab.Erdos700

/-- Step 1: if `q ∤ k` then `q ≤ gcd(dq, C(dq,k))`. -/
theorem prime_le_gcd_choose {q d k : ℕ} (hq : q.Prime) (hd : 0 < d) (hk : ¬ q ∣ k) :
    q ≤ Nat.gcd (d * q) ((d * q).choose k) := by
  have h1 : q ∣ (d * q).choose k :=
    dvd_choose_of_dvd_of_coprime (Dvd.intro_left d rfl) ((hq.coprime_iff_not_dvd).2 hk)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hd hq.pos))
    (Nat.dvd_gcd (Dvd.intro_left d rfl) h1)

/-- Step 2: if `q ∤ C(2^a, j)` then `gcd(2^a q, C(2^a q, jq)) = 2^min(a, v₂)`. -/
theorem gcd_two_pow_mul_prime_choose {q : ℕ} (hq : q.Prime) (a j : ℕ) (hj : j ≤ 2 ^ a)
    (h : ¬ q ∣ (2 ^ a).choose j) :
    Nat.gcd (2 ^ a * q) ((2 ^ a * q).choose (j * q)) =
      2 ^ min a (padicValNat 2 ((2 ^ a * q).choose (j * q))) := by
  have hnd : ¬ q ∣ (2 ^ a * q).choose (j * q) := fun h' =>
    h (((choose_mul_prime_modEq hq (2 ^ a) j).dvd_iff dvd_rfl).1 h')
  rw [Nat.Coprime.gcd_mul_right_cancel _ ((hq.coprime_iff_not_dvd).2 hnd)]
  exact gcd_two_pow a (Nat.choose_pos (Nat.mul_le_mul_right q hj)).ne'

/-- Step 3: if moreover `jq` is odd, the gcd is `2^a`. -/
theorem gcd_two_pow_mul_prime_choose_odd {q : ℕ} (hq : q.Prime) (a j : ℕ)
    (h : ¬ q ∣ (2 ^ a).choose j) (hodd : Odd (j * q)) :
    Nat.gcd (2 ^ a * q) ((2 ^ a * q).choose (j * q)) = 2 ^ a := by
  have hnd : ¬ q ∣ (2 ^ a * q).choose (j * q) := fun h' =>
    h (((choose_mul_prime_modEq hq (2 ^ a) j).dvd_iff dvd_rfl).1 h')
  rw [Nat.Coprime.gcd_mul_right_cancel _ ((hq.coprime_iff_not_dvd).2 hnd)]
  exact Nat.gcd_eq_left (dvd_choose_of_dvd_of_coprime (Dvd.intro _ rfl)
    ((Nat.coprime_two_left.2 hodd).pow_left a))

/-! ### 2-adic valuations (step 4) -/

theorem padicValNat_two_choose_eight_four (q : ℕ) :
    padicValNat 2 ((8 * q).choose (4 * q)) = (Nat.digits 2 q).sum := by
  have h := padicValNat_two_choose_add_digits (n := 8 * q) (k := 4 * q) (by omega)
  have e1 : 8 * q - 4 * q = 4 * q := by omega
  have d8 : (Nat.digits 2 (8 * q)).sum = (Nat.digits 2 q).sum := by
    rw [show 8 * q = 2 * (2 * (2 * q)) by ring]; simp only [digits_two_sum_two_mul]
  have d4 : (Nat.digits 2 (4 * q)).sum = (Nat.digits 2 q).sum := by
    rw [show 4 * q = 2 * (2 * q) by ring]; simp only [digits_two_sum_two_mul]
  rw [e1, d8, d4] at h
  omega

theorem padicValNat_two_choose_eight_two (q : ℕ) :
    padicValNat 2 ((8 * q).choose (2 * q)) = (Nat.digits 2 (3 * q)).sum := by
  have h := padicValNat_two_choose_add_digits (n := 8 * q) (k := 2 * q) (by omega)
  have e1 : 8 * q - 2 * q = 2 * (3 * q) := by omega
  have d8 : (Nat.digits 2 (8 * q)).sum = (Nat.digits 2 q).sum := by
    rw [show 8 * q = 2 * (2 * (2 * q)) by ring]; simp only [digits_two_sum_two_mul]
  rw [e1, d8, digits_two_sum_two_mul, digits_two_sum_two_mul] at h
  omega

theorem padicValNat_two_choose_four_two (q : ℕ) :
    padicValNat 2 ((4 * q).choose (2 * q)) = (Nat.digits 2 q).sum := by
  have h := padicValNat_two_choose_add_digits (n := 4 * q) (k := 2 * q) (by omega)
  have e1 : 4 * q - 2 * q = 2 * q := by omega
  have d4 : (Nat.digits 2 (4 * q)).sum = (Nat.digits 2 q).sum := by
    rw [show 4 * q = 2 * (2 * q) by ring]; simp only [digits_two_sum_two_mul]
  rw [e1, d4, digits_two_sum_two_mul] at h
  omega

/-! ### Small arithmetic facts -/

theorem odd_of_prime_gt {q : ℕ} (hq : q.Prime) (h : 2 < q) : Odd q :=
  hq.odd_of_ne_two (by omega)

theorem not_dvd_choose_eight {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    ¬ q ∣ (2 ^ 3).choose 1 ∧ ¬ q ∣ (2 ^ 3).choose 2 ∧ ¬ q ∣ (2 ^ 3).choose 3 ∧
      ¬ q ∣ (2 ^ 3).choose 4 := by
  have e1 : (2 ^ 3).choose 1 = 8 := by decide
  have e2 : (2 ^ 3).choose 2 = 28 := by decide
  have e3 : (2 ^ 3).choose 3 = 56 := by decide
  have e4 : (2 ^ 3).choose 4 = 70 := by decide
  rw [e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hle := Nat.le_of_dvd (by norm_num) h <;>
    interval_cases q <;> first | omega | (norm_num at hq)

theorem not_dvd_choose_four {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    ¬ q ∣ (2 ^ 2).choose 1 ∧ ¬ q ∣ (2 ^ 2).choose 2 := by
  have e1 : (2 ^ 2).choose 1 = 4 := by decide
  have e2 : (2 ^ 2).choose 2 = 6 := by decide
  rw [e1, e2]
  refine ⟨?_, ?_⟩ <;> intro h <;> have hle := Nat.le_of_dvd (by norm_num) h <;>
    interval_cases q <;> first | omega | (norm_num at hq)

/-! ### `n = 8q` -/

/-- `gcd(8q, C(8q, q)) = 8`. -/
theorem gcd_eight_one {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    Nat.gcd (8 * q) ((8 * q).choose q) = 8 := by
  have h := gcd_two_pow_mul_prime_choose_odd hq 3 1 (not_dvd_choose_eight hq h8).1
    (by simpa using odd_of_prime_gt hq (by omega))
  simpa using h

/-- `gcd(8q, C(8q, 3q)) = 8`. -/
theorem gcd_eight_three {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    Nat.gcd (8 * q) ((8 * q).choose (3 * q)) = 8 := by
  have h := gcd_two_pow_mul_prime_choose_odd hq 3 3 (not_dvd_choose_eight hq h8).2.2.1
    ((by decide : Odd 3).mul (odd_of_prime_gt hq (by omega)))
  simpa using h

/-- `gcd(8q, C(8q, 2q)) = 2^min(3, s(3q))`. -/
theorem gcd_eight_two {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    Nat.gcd (8 * q) ((8 * q).choose (2 * q)) = 2 ^ min 3 (Nat.digits 2 (3 * q)).sum := by
  have h := gcd_two_pow_mul_prime_choose hq 3 2 (by norm_num) (not_dvd_choose_eight hq h8).2.1
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num, padicValNat_two_choose_eight_two] at h
  exact h

/-- `gcd(8q, C(8q, 4q)) = 2^min(3, s(q))`. -/
theorem gcd_eight_four {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    Nat.gcd (8 * q) ((8 * q).choose (4 * q)) = 2 ^ min 3 (Nat.digits 2 q).sum := by
  have h := gcd_two_pow_mul_prime_choose hq 3 4 (by norm_num) (not_dvd_choose_eight hq h8).2.2.2
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num, padicValNat_two_choose_eight_four] at h
  exact h

/-- For odd `x > 1`, `2^min(3, s(x))` is `4` if `x = 2^j + 1` and `8` otherwise. -/
theorem two_pow_min_three_digits {x : ℕ} (hx : Odd x) (h1 : 1 < x) :
    ((∃ j : ℕ, x = 2 ^ j + 1) ∧ 2 ^ min 3 (Nat.digits 2 x).sum = 4) ∨
      ((¬ ∃ j : ℕ, x = 2 ^ j + 1) ∧ 2 ^ min 3 (Nat.digits 2 x).sum = 8) := by
  have h2 := two_le_digits_two_sum_of_odd hx h1
  have hiff := digits_two_sum_eq_two_iff_of_odd hx h1
  by_cases hs : (Nat.digits 2 x).sum = 2
  · left; exact ⟨hiff.1 hs, by rw [hs]; norm_num⟩
  · right
    refine ⟨fun h => hs (hiff.2 h), ?_⟩
    rw [min_eq_left (by omega)]; norm_num

/-- Classification of all values for `n = 8q`: each is `≥ 8`, or equals `4` and then `q` or
`3q` is of the form `2^j + 1`. -/
theorem gcd_eight_class {q : ℕ} (hq : q.Prime) (h8 : 8 < q) {k : ℕ} (hk1 : 1 < k)
    (hk2 : k ≤ 8 * q / 2) :
    8 ≤ Nat.gcd (8 * q) ((8 * q).choose k) ∨
      (Nat.gcd (8 * q) ((8 * q).choose k) = 4 ∧
        ((∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1))) := by
  have hodd := odd_of_prime_gt hq (by omega)
  by_cases hdvd : q ∣ k
  · obtain ⟨j, rfl⟩ := hdvd
    have hj4 : j ≤ 4 := by
      have : q * j ≤ q * 4 := by omega
      exact Nat.le_of_mul_le_mul_left this hq.pos
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · exact h
    rw [mul_comm q j]
    interval_cases j
    · left; rw [one_mul, gcd_eight_one hq h8]
    · rw [gcd_eight_two hq h8]
      rcases two_pow_min_three_digits (x := 3 * q) ((by decide : Odd 3).mul hodd) (by omega)
        with ⟨hf, hv⟩ | ⟨-, hv⟩
      · right; exact ⟨hv, Or.inr hf⟩
      · left; omega
    · left; rw [gcd_eight_three hq h8]
    · rw [gcd_eight_four hq h8]
      rcases two_pow_min_three_digits hodd (by omega : 1 < q) with ⟨hf, hv⟩ | ⟨-, hv⟩
      · right; exact ⟨hv, Or.inl hf⟩
      · left; omega
  · left
    exact le_trans (by omega) (prime_le_gcd_choose hq (by norm_num) hdvd)

/-- If `q = 2^j + 1` then `k = 4q` gives the value `4`. -/
theorem gcd_eight_four_eq_four {q : ℕ} (hq : q.Prime) (h8 : 8 < q)
    (h : ∃ j : ℕ, q = 2 ^ j + 1) :
    Nat.gcd (8 * q) ((8 * q).choose (4 * q)) = 4 := by
  rw [gcd_eight_four hq h8]
  rcases two_pow_min_three_digits (odd_of_prime_gt hq (by omega)) (by omega : 1 < q)
    with ⟨-, hv⟩ | ⟨hf, -⟩
  · exact hv
  · exact absurd h hf

/-- If `3q = 2^j + 1` then `k = 2q` gives the value `4`. -/
theorem gcd_eight_two_eq_four {q : ℕ} (hq : q.Prime) (h8 : 8 < q)
    (h : ∃ j : ℕ, 3 * q = 2 ^ j + 1) :
    Nat.gcd (8 * q) ((8 * q).choose (2 * q)) = 4 := by
  rw [gcd_eight_two hq h8]
  rcases two_pow_min_three_digits (x := 3 * q)
    ((by decide : Odd 3).mul (odd_of_prime_gt hq (by omega))) (by omega) with ⟨-, hv⟩ | ⟨hf, -⟩
  · exact hv
  · exact absurd h hf

/-! ### `n = 4q` -/

/-- `gcd(4q, C(4q, q)) = 4`. -/
theorem gcd_four_one {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    Nat.gcd (4 * q) ((4 * q).choose q) = 4 := by
  have h := gcd_two_pow_mul_prime_choose_odd hq 2 1 (not_dvd_choose_four hq h5).1
    (by simpa using odd_of_prime_gt hq (by omega))
  simpa using h

/-- `gcd(4q, C(4q, 2q)) = 4`. -/
theorem gcd_four_two {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) :
    Nat.gcd (4 * q) ((4 * q).choose (2 * q)) = 4 := by
  have h := gcd_two_pow_mul_prime_choose hq 2 2 (by norm_num) (not_dvd_choose_four hq h5).2
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, padicValNat_two_choose_four_two] at h
  rw [h, min_eq_left (two_le_digits_two_sum_of_odd (odd_of_prime_gt hq (by omega)) (by omega))]
  norm_num

/-- Every value for `n = 4q` is at least `4`. -/
theorem four_le_gcd_four {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) {k : ℕ} (hk1 : 1 < k)
    (hk2 : k ≤ 4 * q / 2) :
    4 ≤ Nat.gcd (4 * q) ((4 * q).choose k) := by
  by_cases hdvd : q ∣ k
  · obtain ⟨j, rfl⟩ := hdvd
    have hj2 : j ≤ 2 := by
      have : q * j ≤ q * 2 := by omega
      exact Nat.le_of_mul_le_mul_left this hq.pos
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · omega
      · exact h
    rw [mul_comm q j]
    interval_cases j
    · rw [one_mul, gcd_four_one hq h5]
    · rw [gcd_four_two hq h5]
  · exact le_trans (by omega) (prime_le_gcd_choose hq (by norm_num) hdvd)

/-! ### `sInf` -/

/-- `sInf S = m` when `m ∈ S` is a lower bound of `S ⊆ ℕ`. -/
theorem sInf_eq_of_mem_of_le {S : Set ℕ} {m : ℕ} (hm : m ∈ S) (h : ∀ x ∈ S, m ≤ x) :
    sInf S = m :=
  le_antisymm (Nat.sInf_le hm) (h _ (Nat.sInf_mem ⟨m, hm⟩))

/-! ### The minimum for `n = 8q` (step 6) -/

/-- `f(8q) = 4` iff `q = 2^j + 1` or `3q = 2^j + 1`. -/
theorem sInf_eight_eq_four_iff {q : ℕ} (hq : q.Prime) (h8 : 8 < q) :
    sInf {m : ℕ | ∃ k, 1 < k ∧ k ≤ 8 * q / 2 ∧ m = Nat.gcd (8 * q) ((8 * q).choose k)} = 4 ↔
      (∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1) := by
  constructor
  · intro h
    have hmem := Nat.sInf_mem (s := {m : ℕ | ∃ k, 1 < k ∧ k ≤ 8 * q / 2 ∧
      m = Nat.gcd (8 * q) ((8 * q).choose k)})
      ⟨8, q, by omega, by omega, (gcd_eight_one hq h8).symm⟩
    rw [h] at hmem
    obtain ⟨k, hk1, hk2, hk⟩ := hmem
    rcases gcd_eight_class hq h8 hk1 hk2 with h' | ⟨-, h'⟩
    · omega
    · exact h'
  · intro h
    refine sInf_eq_of_mem_of_le ?_ ?_
    · rcases h with h | h
      · exact ⟨4 * q, by omega, by omega, (gcd_eight_four_eq_four hq h8 h).symm⟩
      · exact ⟨2 * q, by omega, by omega, (gcd_eight_two_eq_four hq h8 h).symm⟩
    · rintro x ⟨k, hk1, hk2, rfl⟩
      rcases gcd_eight_class hq h8 hk1 hk2 with h' | ⟨h', -⟩ <;> omega

/-- `f(8q) = 8` when neither `q` nor `3q` is of the form `2^j + 1`. -/
theorem sInf_eight_eq_eight_of_not {q : ℕ} (hq : q.Prime) (h8 : 8 < q)
    (hf : ¬ ((∃ j : ℕ, q = 2 ^ j + 1) ∨ (∃ j : ℕ, 3 * q = 2 ^ j + 1))) :
    sInf {m : ℕ | ∃ k, 1 < k ∧ k ≤ 8 * q / 2 ∧ m = Nat.gcd (8 * q) ((8 * q).choose k)} = 8 := by
  refine sInf_eq_of_mem_of_le ⟨q, by omega, by omega, (gcd_eight_one hq h8).symm⟩ ?_
  rintro x ⟨k, hk1, hk2, rfl⟩
  rcases gcd_eight_class hq h8 hk1 hk2 with h' | ⟨-, h'⟩
  · exact h'
  · exact absurd h' hf

end Mathlab.Erdos700
