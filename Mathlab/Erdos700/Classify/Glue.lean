module

public import Mathlib
public import Mathlab.Erdos700.PadicCompat
public import Mathlab.Erdos700.EightQ.Values
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Legendre
public import Mathlab.Erdos700.Classify.Shift
public import Mathlab.Erdos700.Classify.AbsorbVal
public import Mathlab.Erdos700.Classify.MemShift
public import Mathlab.Erdos700.Classify.GcdMulPrime
public import Mathlab.Erdos700.Classify.LPrime
public import Mathlab.Erdos700.Classify.LFour
public import Mathlab.Erdos700.Classify.MemLEight
public import Mathlab.Erdos700.Classify.EightDigits
public import Mathlab.Erdos700.Classify.MemLNine
public import Mathlab.Erdos700.Classify.NineDigits
public import Mathlab.Erdos700.Classify.Counting
public import Mathlab.Erdos700.Classify.CompositeCases
public import Mathlab.Erdos700.Classify.BlockCard
public import Mathlab.Erdos700.Classify.BlockLt
public import Mathlab.Erdos700.Classify.BlockGe
public import Mathlab.Erdos700.Classify.BlockMod
public import Mathlab.Erdos700.Classify.F16Carries
public import Mathlab.Erdos700.Classify.F27Carries
public import Mathlab.Erdos700.Classify.MidCard
public import Mathlab.Erdos700.Classify.MidBounds
public import Mathlab.Erdos700.Classify.MidCarry
public import Mathlab.Erdos700.Classify.SepCarry
public import Mathlab.Erdos700.Classify.SepSum
public import Mathlab.Erdos700.Classify.SepCoprime
public import Mathlab.Erdos700.Classify.SepCard
public import Mathlab.Erdos700.Classify.SepLt
public import Mathlab.Erdos700.Classify.SepGt

@[expose] public section

/-!
# Glue between the leaf lemmas and the statements in `Mathlab/Erdos700/Classify.lean`

No `sorry` here: everything is derived from the leaf files in this directory.
-/

namespace Mathlab.Erdos700

/-! ### Reduction (step R) -/

/-- Step R: `f(dq) = min_{1 ≤ j ≤ d/2} gcd(d, C(dq, jq))` for a prime `q > d ≥ 2`. -/
theorem sInf_mul_prime_eq_inf' {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hdq : d < q)
    (hne : (Finset.Icc 1 (d / 2)).Nonempty) :
    sInf {m : ℕ | ∃ k, 1 < k ∧ k ≤ d * q / 2 ∧ m = Nat.gcd (d * q) ((d * q).choose k)} =
      (Finset.Icc 1 (d / 2)).inf' hne (fun j => Nat.gcd d ((d * q).choose (j * q))) := by
  have hq1 : 1 < q := hq.one_lt
  obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun j => Nat.gcd d ((d * q).choose (j * q)))
  rw [Finset.mem_Icc] at hj₀
  have hj₀d : j₀ ≤ d := le_trans hj₀.2 (Nat.div_le_self d 2)
  have hk : j₀ * q ≤ d * q / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : j₀ * 2 ≤ d := by omega
    calc j₀ * q * 2 = j₀ * 2 * q := by ring
      _ ≤ d * q := Nat.mul_le_mul_right q this
  refine sInf_eq_of_mem_of_le ⟨j₀ * q, ?_, hk, ?_⟩ ?_
  · calc 1 < q := hq1
      _ ≤ j₀ * q := Nat.le_mul_of_pos_left q (by omega)
  · rw [hj₀eq, gcd_mul_prime_choose_mul hq hdq hj₀d]
  · rintro x ⟨k, hk1, hk2, rfl⟩
    by_cases hqk : q ∣ k
    · obtain ⟨j, rfl⟩ := hqk
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp at hk1
        · exact h
      have hj2 : j ≤ d / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)] at hk2 ⊢
        have h2 : q * (j * 2) ≤ q * d := by
          calc q * (j * 2) = q * j * 2 := by ring
            _ ≤ d * q := hk2
            _ = q * d := by ring
        exact Nat.le_of_mul_le_mul_left h2 hq.pos
      have hjd : j ≤ d := le_trans hj2 (Nat.div_le_self d 2)
      rw [mul_comm q j, gcd_mul_prime_choose_mul hq hdq hjd]
      exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
    · have h1 : q ≤ Nat.gcd (d * q) ((d * q).choose k) :=
        prime_le_gcd_choose hq (by omega) hqk
      have h2 : (Finset.Icc 1 (d / 2)).inf' hne (fun j => Nat.gcd d ((d * q).choose (j * q))) ≤ d := by
        rw [hj₀eq]
        exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
      omega

/-! ### The thin cases (steps 8, 9) -/

/-- Steps 8a + 8b. -/
theorem L_eight_eq :
    L 8 = {m | ∃ i, 3 ≤ i ∧ m = 2 ^ i + 1} ∪ {m | ∃ i, 5 ≤ i ∧ Odd i ∧ 3 * m = 2 ^ i + 1} := by
  ext m
  rw [mem_L_eight_iff, eight_digit_char]
  rfl

/-- Steps 9a + 9b. -/
theorem L_nine_eq : L 9 = {m | ∃ i, 3 ≤ i ∧ 2 * m = 3 ^ i + 1} := by
  ext m
  rw [mem_L_nine_iff, nine_digit_char]
  rfl

/-! ### The families (steps PA, PB, PC) -/

/-- The common shape of the lower-bound families: `2^n` members of `L d` below `B^(n+K)`. -/
def HasFamily (d : ℕ) : Prop :=
  ∃ B K n₀ : ℕ, 2 ≤ B ∧ ∀ n ≥ n₀, ∃ T : Finset ℕ, 2 ^ n ≤ T.card ∧
    ∀ m ∈ T, m ∈ L d ∧ 1 ≤ m ∧ m < B ^ (n + K)

/-- Step PA: `d = l^a r`, `l ∤ r`, `r ≥ 2`. -/
theorem hasFamily_not_primePow {l a r : ℕ} (hl : l.Prime) (ha : 1 ≤ a) (hr : 2 ≤ r)
    (hlr : ¬ l ∣ r) : HasFamily (l ^ a * r) := by
  have := Fact.mk hl
  have hl2 : 2 ≤ l := hl.two_le
  have hrG : r ≤ l ^ r := (Nat.lt_pow_self hl2).le
  have hr1 : 1 ≤ r := by omega
  refine ⟨l ^ r, sepB r r + 1, a, ?_, ?_⟩
  · calc 2 ≤ r := hr
      _ ≤ l ^ r := hrG
  intro n hn
  refine ⟨sepFamily l r r n, (sepFamily_card hl2 hr1 hr1 n).ge, ?_⟩
  intro m hm
  have hgt : l ^ a * r < m := sepFamily_gt hl2 hr1 hrG hn hm
  have hlt := sepFamily_lt hl2 hr1 hr1 hm
  refine ⟨?_, by omega, hlt⟩
  obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hm
  have hc := sepNum_coprime hl hlr hr1 hr1 a (insert n U)
  obtain ⟨E, hE, hsum⟩ := sepNum_eq_sum (l := l) hr1 hr1 (insert n U)
  have hv := padicValNat_choose_separated hl hlr hr1 hrG E hE
  rw [← hsum] at hv
  refine mem_L_of_shift (b := a) (r := r) (t := 1) hl rfl le_rfl (by omega) ?_ hgt hc
  rw [one_mul, hv]
  have hd : l ^ a * r ≠ 0 := by positivity
  have : l ^ a ∣ l ^ a * r := Dvd.intro _ rfl
  have := (pv_dvd_iff_le hd).1 this
  omega

/-- Step PC, base 2: `d = 2^a`, `a ≥ 4`. -/
theorem hasFamily_two_pow {a : ℕ} (ha : 4 ≤ a) : HasFamily (2 ^ a) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨16, 1, a + 1, by norm_num, ?_⟩
  intro n hn
  refine ⟨blockFamily 2 [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0] n,
    (blockFamily_card (by norm_num) _ _ _ 1 0 [1, 0] [1, 1, 0] rfl rfl (by norm_num)
      (by decide) n).ge, ?_⟩
  intro m hm
  obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hm
  set w := List.ofFn ω with hw
  have hlen : w.length = n := by simp [hw]
  have hne : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hlt := blockNum_lt (b := 2) (by norm_num) [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0]
    (by decide) w
  have hge := pow_length_le_blockNum (b := 2) (by norm_num) [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0]
    (by simp) ⟨1, by simp, by norm_num⟩ ⟨1, by simp, by norm_num⟩ w hne
  have hmod := blockNum_mod 2 1 [1, 1, 0] [1, 1, 0] [0, 1, 1, 0] w
  have hcar := padicValNat_choose_F16 w
  set m := blockNum 2 [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0] w with hmdef
  rw [hlen] at hlt hge
  have hgt : 2 ^ a < m := by
    calc 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ m := hge
  refine ⟨?_, by omega, ?_⟩
  · have hd : (2 : ℕ) ^ a = 2 ^ (a - 3) * 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      omega
    refine mem_L_of_shift (b := a - 3) (r := 8) (t := 3) Nat.prime_two hd (by norm_num)
      (by norm_num) ?_ hgt ?_
    · rw [hcar, pv_prime_pow]
      omega
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right, Nat.odd_iff]
      simpa using hmod
  · calc m < 2 ^ (4 + n * 4) := by simpa using hlt
      _ = 16 ^ (n + 1) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        congr 1
        ring

/-- Step PC, base 3: `d = 3^a`, `a ≥ 3`. -/
theorem hasFamily_three_pow {a : ℕ} (ha : 3 ≤ a) : HasFamily (3 ^ a) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨27, 1, a + 1, by norm_num, ?_⟩
  intro n hn
  refine ⟨blockFamily 3 [1, 1, 2] [1, 2] [0, 1, 2] n,
    (blockFamily_card (by norm_num) _ _ _ 1 0 [2] [1, 2] rfl rfl (by norm_num)
      (by decide) n).ge, ?_⟩
  intro m hm
  obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hm
  set w := List.ofFn ω with hw
  have hlen : w.length = n := by simp [hw]
  have hne : w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hlt := blockNum_lt (b := 3) (by norm_num) [1, 1, 2] [1, 2] [0, 1, 2] (by decide) w
  have hge := pow_length_le_blockNum (b := 3) (by norm_num) [1, 1, 2] [1, 2] [0, 1, 2]
    (by simp) ⟨1, by simp, by norm_num⟩ ⟨1, by simp, by norm_num⟩ w hne
  have hmod := blockNum_mod 3 1 [1, 2] [1, 2] [0, 1, 2] w
  have hcar := padicValNat_choose_F27 w
  set m := blockNum 3 [1, 1, 2] [1, 2] [0, 1, 2] w with hmdef
  rw [hlen] at hlt hge
  have hgt : 3 ^ a < m := by
    calc 3 ^ a < 3 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ m := hge
  refine ⟨?_, by omega, ?_⟩
  · have hd : (3 : ℕ) ^ a = 3 ^ (a - 2) * 9 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    refine mem_L_of_shift (b := a - 2) (r := 9) (t := 4) Nat.prime_three hd (by norm_num)
      (by norm_num) ?_ hgt ?_
    · rw [hcar, pv_prime_pow]
      omega
    · apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
      omega
  · calc m < 3 ^ (3 + n * 3) := by simpa using hlt
      _ = 27 ^ (n + 1) := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]
        congr 1
        ring

/-- Step PB: `d = l^a`, `l ≥ 5` prime, `a ≥ 2`. -/
theorem hasFamily_prime_pow {l a : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (ha : 2 ≤ a) :
    HasFamily (l ^ a) := by
  have := Fact.mk hl
  refine ⟨l, 1, a, by omega, ?_⟩
  intro n hn
  refine ⟨midFamily l (n + 1), (midFamily_card h5 n).ge, ?_⟩
  intro m hm
  obtain ⟨hge, hlt, hndvd⟩ := midFamily_bounds h5 hm
  have hcar := midFamily_one_carry hl h5 (by omega : 2 ≤ n + 1) hm
  have hgt : l ^ a < m := by
    have h1 : l ^ a ≤ l ^ n := Nat.pow_le_pow_right (by omega) hn
    have h2 : 0 < l ^ n := by positivity
    omega
  refine ⟨?_, by omega, hlt⟩
  have hd : l ^ a = l ^ (a - 1) * l := by
    rw [← pow_succ]
    congr 1
    omega
  refine mem_L_of_shift (b := a - 1) (r := l) (t := 2) hl hd (by norm_num) (by omega) ?_ hgt ?_
  · rw [hcar, pv_prime_pow]
    omega
  · exact Nat.Coprime.pow_right _ ((hl.coprime_iff_not_dvd.2 hndvd).symm)

/-- Steps P1 + PA + PB + PC: every composite `d ∉ {4, 8, 9}` has a family. -/
theorem hasFamily_of_composite {d : ℕ} (hd : 2 ≤ d) (hp : ¬ d.Prime) (h4 : d ≠ 4) (h8 : d ≠ 8)
    (h9 : d ≠ 9) : HasFamily d := by
  rcases composite_cases hd hp h4 h8 h9 with
    ⟨l, a, r, hl, ha, hr, hlr, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨l, a, hl, h5, ha, rfl⟩
  · exact hasFamily_not_primePow hl ha hr hlr
  · exact hasFamily_two_pow ha
  · exact hasFamily_three_pow ha
  · exact hasFamily_prime_pow hl h5 ha

/-- Step P0 applied to `L d`. -/
theorem L_poly_of_composite {d : ℕ} [DecidablePred (· ∈ L d)] (hd : 2 ≤ d) (hp : ¬ d.Prime)
    (h4 : d ≠ 4) (h8 : d ≠ 8) (h9 : d ≠ 9) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ c ≤ ((Finset.Icc 1 x).filter (· ∈ L d)).card := by
  obtain ⟨B, K, n₀, hB, h⟩ := hasFamily_of_composite hd hp h4 h8 h9
  exact exists_rpow_le_card_of_family (L d) B K n₀ hB h

/-- `L d ≠ ∅` for composite `d ≠ 4` (from the families, and the explicit members
`9 ∈ L 8`, `14 ∈ L 9`). -/
theorem L_nonempty_of_composite {d : ℕ} (hd : 2 ≤ d) (hp : ¬ d.Prime) (h4 : d ≠ 4) :
    (L d).Nonempty := by
  by_cases h8 : d = 8
  · subst h8
    refine ⟨9, ?_⟩
    rw [L_eight_eq]
    exact Or.inl ⟨3, le_rfl, by norm_num⟩
  by_cases h9 : d = 9
  · subst h9
    refine ⟨14, ?_⟩
    rw [L_nine_eq]
    exact ⟨3, le_rfl, by norm_num⟩
  obtain ⟨B, K, n₀, -, h⟩ := hasFamily_of_composite hd hp h4 h8 h9
  obtain ⟨T, hT, hmem⟩ := h n₀ le_rfl
  have hpos : 0 < T.card := lt_of_lt_of_le (by positivity) hT
  obtain ⟨m, hm⟩ := Finset.card_pos.1 hpos
  exact ⟨m, (hmem m hm).1⟩

end Mathlab.Erdos700
