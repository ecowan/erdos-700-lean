module

public import Mathlib

@[expose] public section

/-!
# From `2^n` members below `B^(n+K)` to a polynomial lower bound

Step P0 of `targets/erdos/700-classify/TARGET.md` (the counting paragraphs of P1 (e), P2
Theorem 2 (iii)–(iv), P3 Theorem 4.4).
-/

namespace Mathlab.Erdos700

/-- If for every `n ≥ n₀` the set `S` has at least `2^n` members in `[1, B^(n+K))`, then
`#(S ∩ [1, x]) ≥ x^c` for some `c > 0` and all large `x`.

Proof sketch: take `c = Real.log 2 / (2 * Real.log B)`. For `x ≥ B ^ (n₀ + K)` put
`n = Nat.log B x - K ≥ n₀`, so `B ^ (n + K) ≤ x` (`Nat.pow_log_le_self`) and the given `T`
is a subset of the filter (`Finset.card_le_card`). `x < B ^ (Nat.log B x + 1)`
(`Nat.lt_pow_succ_log_self`) gives `x ^ (2c) = 2 ^ (log x / log B) ≤ 2 ^ (n + K + 1)`
(`Real.rpow_def_of_pos`, `Real.rpow_natCast`, `Real.log_le_log`), hence
`2 ^ n ≥ x ^ (2c) / 2 ^ (K + 1) ≥ x ^ c` once `x ^ c ≥ 2 ^ (K + 1)`, which holds for
`x ≥ B ^ (2 * (K + 1))`. Choose `x₀ = max (B ^ (n₀ + K)) (B ^ (2 * (K + 1)))`. -/
theorem exists_rpow_le_card_of_family (S : Set ℕ) [DecidablePred (· ∈ S)] (B K n₀ : ℕ)
    (hB : 2 ≤ B)
    (h : ∀ n ≥ n₀, ∃ T : Finset ℕ, 2 ^ n ≤ T.card ∧ ∀ m ∈ T, m ∈ S ∧ 1 ≤ m ∧ m < B ^ (n + K)) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      (x : ℝ) ^ c ≤ ((Finset.Icc 1 x).filter (· ∈ S)).card := by
  have hB1 : (1:ℝ) < B := by exact_mod_cast hB
  have hlB : 0 < Real.log B := Real.log_pos hB1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < B := by omega
  set c : ℝ := Real.log 2 / (2 * Real.log B) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, B ^ (n₀ + K + 2 * K + 1), fun x hx => ?_⟩
  set s : ℝ := (B:ℝ) ^ c with hs
  have hs2 : s ^ 2 = 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.rpow_def_of_pos (by positivity)]
    have : Real.log B * (c * ((2:ℕ):ℝ)) = Real.log 2 := by
      rw [hc]; push_cast; field_simp
    rw [this, Real.exp_log (by norm_num)]
  have hs1 : 1 ≤ s := Real.one_le_rpow hB1.le hcpos.le
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set L := Nat.log B x with hL
  have hLge : n₀ + K + 2 * K + 1 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le hB hx
  have h1 : B ^ L ≤ x := Nat.pow_log_le_self B hxpos.ne'
  have h2 : x < B ^ (L + 1) := Nat.lt_pow_succ_log_self hB x
  obtain ⟨T, hT, hTm⟩ := h (L - K) (by omega)
  have hsub : T ⊆ (Finset.Icc 1 x).filter (· ∈ S) := by
    intro m hm
    obtain ⟨a, b, d⟩ := hTm m hm
    have : B ^ (L - K + K) ≤ B ^ L := Nat.pow_le_pow_right hB0 (by omega)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨b, by omega⟩, a⟩
  have hcard := Finset.card_le_card hsub
  have h3 : (x:ℝ) ^ c ≤ ((B ^ (L + 1) : ℕ) : ℝ) ^ c :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2.le) hcpos.le
  have h4 : ((B ^ (L + 1) : ℕ) : ℝ) ^ c = s ^ (L + 1) := by
    rw [hs, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
  have h5 : s ^ (L + 1) ≤ s ^ (2 * (L - K)) := pow_le_pow_right₀ hs1 (by omega)
  have h6 : s ^ (2 * (L - K)) = 2 ^ (L - K) := by rw [pow_mul, hs2]
  have h7 : (2:ℝ) ^ (L - K) ≤ T.card := by exact_mod_cast hT
  have h8 : (T.card : ℝ) ≤ (((Finset.Icc 1 x).filter (· ∈ S)).card : ℝ) := by exact_mod_cast hcard
  linarith

end Mathlab.Erdos700
