module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Legendre

@[expose] public section

/-!
# The two-letter family: exactly one carry in `2m + (l-2)m`

Step PB3 of `targets/erdos/700-classify/TARGET.md` (P2 Lemma 1, with all `e_i ∈ {0, 1}`,
`e_0 = 1`; this is the key lemma reproduced at stage 5).
-/

namespace Mathlab.Erdos700


private lemma ds_step {l a y : ℕ} (hl : 2 ≤ l) (ha : a < l) :
    (Nat.digits l (a + l * y)).sum = a + (Nat.digits l y).sum := by
  by_cases h : a ≠ 0 ∨ y ≠ 0
  · rw [Nat.digits_add l hl a y ha h]; simp
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    simp

private lemma T_succ (l g n : ℕ) (e : ℕ → ℕ) :
    ∑ i ∈ Finset.range (n + 1), (g + e i) * l ^ i =
      (g + e 0) + l * ∑ i ∈ Finset.range n, (g + e (i + 1)) * l ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma ds_T {l g : ℕ} (hl : 2 ≤ l) (hg : g + 1 < l) (e : ℕ → ℕ) (he : ∀ i, e i ≤ 1) (n : ℕ) :
    (Nat.digits l (∑ i ∈ Finset.range n, (g + e i) * l ^ i)).sum =
      n * g + ∑ i ∈ Finset.range n, e i := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    rw [T_succ, ds_step hl (by have := he 0; omega), ih (fun i => e (i + 1)) (fun i => he _),
      Finset.sum_range_succ' _ n]
    ring

private lemma ds_two {l g : ℕ} (hl : 3 ≤ l) (hlg : l = 2 * g + 1) (e : ℕ → ℕ) (he : ∀ i, e i ≤ 1)
    (n : ℕ) :
    (Nat.digits l (2 * ∑ i ∈ Finset.range n, (g + e i) * l ^ i + 1)).sum =
      2 * ∑ i ∈ Finset.range n, e i + 1 := by
  induction n generalizing e with
  | zero => simp; exact Nat.digits_of_lt l 1 one_ne_zero (by omega) ▸ by simp
  | succ n ih =>
    have h0 := he 0
    have : 2 * ∑ i ∈ Finset.range (n + 1), (g + e i) * l ^ i + 1 =
        (2 * e 0) + l * (2 * ∑ i ∈ Finset.range n, (g + e (i + 1)) * l ^ i + 1) := by
      rw [T_succ]; subst hlg; ring
    rw [this, ds_step (by omega) (by omega), ih (fun i => e (i + 1)) (fun i => he _),
      Finset.sum_range_succ' _ n]
    ring

private lemma ds_lm2 {h : ℕ} (e : ℕ → ℕ) (he : ∀ i, e i ≤ 1) (n c : ℕ) (hc : c ≤ h + 2) :
    (Nat.digits (2 * h + 5) ((2 * h + 3) * ∑ i ∈ Finset.range n, (h + 2 + e i) * (2 * h + 5) ^ i
        + c)).sum + ∑ i ∈ Finset.range n, e i =
      n * (h + 2) + c + (if 0 < n ∧ e 0 = 1 ∧ c = 0 then 2 * h + 4 else 0) := by
  induction n generalizing e c with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, add_zero, lt_irrefl,
      false_and, ite_false, zero_mul]
    by_cases h0 : c = 0
    · subst h0; simp
    · rw [Nat.digits_of_lt _ _ h0 (by omega)]; simp
  | succ n ih =>
    have h0 := he 0
    have hT := T_succ (2 * h + 5) (h + 2) n e
    have step : ∀ d c' : ℕ, d < 2 * h + 5 → c' ≤ h + 2 → c' ≠ 0 →
        (2 * h + 3) * (h + 2 + e 0) + c = d + (2 * h + 5) * c' →
        (Nat.digits (2 * h + 5) ((2 * h + 3) * ∑ i ∈ Finset.range (n + 1),
          (h + 2 + e i) * (2 * h + 5) ^ i + c)).sum + ∑ i ∈ Finset.range (n + 1), e i =
        d + e 0 + (n * (h + 2) + c') := by
      intro d c' hd hc' hc'0 hdc
      have hX : (2 * h + 3) * ∑ i ∈ Finset.range (n + 1), (h + 2 + e i) * (2 * h + 5) ^ i + c =
          d + (2 * h + 5) * ((2 * h + 3) * ∑ i ∈ Finset.range n,
            (h + 2 + e (i + 1)) * (2 * h + 5) ^ i + c') := by
        rw [hT]
        have : (2 * h + 3) * (h + 2 + e 0 + (2 * h + 5) * ∑ i ∈ Finset.range n,
            (h + 2 + e (i + 1)) * (2 * h + 5) ^ i) + c =
            ((2 * h + 3) * (h + 2 + e 0) + c) + (2 * h + 5) * ((2 * h + 3) * ∑ i ∈ Finset.range n,
            (h + 2 + e (i + 1)) * (2 * h + 5) ^ i) := by ring
        rw [this, hdc]; ring
      have ih' := ih (fun i => e (i + 1)) (fun i => he _) c' hc'
      have hz : ¬ (0 < n ∧ e (0 + 1) = 1 ∧ c' = 0) := fun hh => hc'0 hh.2.2
      simp only [hz, ite_false, add_zero] at ih'
      rw [hX, ds_step (by omega) hd, Finset.sum_range_succ' _ n]
      omega
    by_cases he0 : e 0 = 0
    · have := step (1 + c) (h + 1) (by omega) (by omega) (by omega) (by rw [he0]; ring)
      rw [he0] at this ⊢
      simp at this ⊢
      nlinarith
    · have he1 : e 0 = 1 := by omega
      by_cases hc0 : c = 0
      · have := step (2 * h + 4) (h + 1) (by omega) (by omega) (by omega)
          (by rw [he1, hc0]; ring)
        simp [he1, hc0] at this ⊢
        nlinarith
      · have := step (c - 1) (h + 2) (by omega) (by omega) (by omega)
          (by rw [he1]; obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩; simp; ring)
        simp only [he1, hc0, ite_false, add_zero, and_false, ite_false] at this ⊢
        rw [this, Nat.sub_add_cancel (by omega : 1 ≤ c)]; ring

/-- For a prime `l ≥ 5`, `k ≥ 2`, and `m` with `k` base-`l` digits all in `{g, g+1}`,
`g = (l-1)/2`, lowest digit `g+1`: `v_l(C(lm, 2m)) = 1`.

Proof sketch (P2 Lemma 1): write `e_i ∈ {0,1}` for the indicator, `e_0 = 1`. Then
* `2m = (2e_0 - 1) + ∑_{1 ≤ i < k} 2e_i l^i + l^k`, digits in range, `s(2m) = 2 ∑ e_i`;
* `(l-2)m = b_0 + … + b_k l^k` with `b_0 = l + 1 - 2e_0`, `b_1 = g + e_0 - 1 - 2e_1`,
  `b_i = g + e_{i-1} - 2e_i` (`2 ≤ i < k`), `b_k = g + e_{k-1} - 1`, all in `[0, l-1]`
  (uses `g ≥ 2`), `s((l-2)m) = l - 1 + kg - ∑ e_i`;
* `s(lm) = s(m) = kg + ∑ e_i`.
So `s(2m) + s((l-2)m) - s(lm) = l - 1` and
`sub_one_mul_padicValNat_choose_add_digits` (with `l * m - 2 * m = (l - 2) * m`) gives
`(l - 1) * v = l - 1`. Digit sums of explicit expansions: `Nat.digits_add_two_add_one`,
`Nat.digits_def'`, or `Nat.ofDigits_digits`/`Nat.digits_ofDigits` on explicit digit lists. An
induction on `k` (peeling the top digit) is likely easier than a closed form. -/
theorem midFamily_one_carry {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) {k : ℕ} (hk : 2 ≤ k) {m : ℕ}
    (hm : m ∈ midFamily l k) : padicValNat l ((l * m).choose (2 * m)) = 1 := by
  obtain ⟨a, ha⟩ : Odd l := hl.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨h, rfl⟩ : ∃ h, l = 2 * h + 5 := ⟨a - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hm
  unfold midNum
  have hg : (2 * h + 5 - 1) / 2 = h + 2 := by omega
  rw [hg]
  set e : ℕ → ℕ := fun i => if i = 0 ∨ i ∈ U then 1 else 0 with he_def
  have he : ∀ i, e i ≤ 1 := fun i => by simp only [he_def]; split_ifs <;> omega
  have he0 : e 0 = 1 := by simp [he_def]
  change padicValNat (2 * h + 5) (((2 * h + 5) * ∑ i ∈ Finset.range (n + 1), (h + 2 + e i) * (2 * h + 5) ^ i).choose (2 * ∑ i ∈ Finset.range (n + 1), (h + 2 + e i) * (2 * h + 5) ^ i)) = 1
  generalize hM : ∑ i ∈ Finset.range (n + 1), (h + 2 + e i) * (2 * h + 5) ^ i = M at *
  have h1 := sub_one_mul_padicValNat_choose_add_digits hl
    (n := (2 * h + 5) * M) (k := 2 * M) (by nlinarith)
  have hsub : (2 * h + 5) * M - 2 * M = (2 * h + 3) * M := by
    have : (2 * h + 5) * M = (2 * h + 3) * M + 2 * M := by ring
    omega
  rw [hsub] at h1
  have sM := ds_T (l := 2 * h + 5) (g := h + 2) (by omega) (by omega) e he (n + 1)
  rw [hM] at sM
  have slm : (Nat.digits (2 * h + 5) ((2 * h + 5) * M)).sum = (Nat.digits (2 * h + 5) M).sum := by
    have := ds_step (l := 2 * h + 5) (a := 0) (y := M) (by omega) (by omega)
    simpa using this
  have s2 : (Nat.digits (2 * h + 5) (2 * M)).sum = 2 * ∑ i ∈ Finset.range (n + 1), e i := by
    have h2 := ds_two (l := 2 * h + 5) (g := h + 2) (by omega) (by omega) (fun i => e (i + 1))
      (fun i => he _) n
    have : 2 * M = 1 + (2 * h + 5) * (2 * ∑ i ∈ Finset.range n, (h + 2 + e (i + 1)) * (2 * h + 5) ^ i + 1) := by
      rw [← hM, T_succ, he0]; ring
    rw [this, ds_step (by omega) (by omega), h2, Finset.sum_range_succ' _ n, he0]
    ring
  have s3 := ds_lm2 (h := h) e he (n + 1) 0 (by omega)
  rw [hM] at s3
  simp only [add_zero, he0, ite_true, Nat.succ_pos, and_self] at s3
  rw [slm] at h1
  rw [sM] at h1
  rw [s2] at h1
  have key : (2 * h + 4) * padicValNat (2 * h + 5) (((2 * h + 5) * M).choose (2 * M)) = 2 * h + 4 := by
    have : 2 * h + 5 - 1 = 2 * h + 4 := by omega
    rw [this] at h1
    nlinarith
  nlinarith [key]

end Mathlab.Erdos700
