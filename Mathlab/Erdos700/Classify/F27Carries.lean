module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Legendre

@[expose] public section

/-!
# The family `F_27`: exactly two carries in `4m + 5m` (base 3)

Step PC6 of `targets/erdos/700-classify/TARGET.md` (P3 §4.1, §4.3, Proposition 4.3 and the trace
tables for head `112`, loops `12` and `012`; the third loop `112` of P3 is not used).
-/

namespace Mathlab.Erdos700

private theorem s3_key (a y : ℕ) (ha : a < 3) :
    (Nat.digits 3 (a + 3 * y)).sum = a + (Nat.digits 3 y).sum := by
  rcases Nat.eq_zero_or_pos (a + 3 * y) with h | h
  · have h1 : a = 0 := by omega
    have h2 : y = 0 := by omega
    subst h1; subst h2; simp
  · rw [Nat.digits_def' (by norm_num) h]
    have e1 : (a + 3 * y) % 3 = a := by omega
    have e2 : (a + 3 * y) / 3 = y := by omega
    rw [e1, e2]; simp

private theorem s3_add_mul (k : ℕ) : ∀ (a x : ℕ), a < 3 ^ k →
    (Nat.digits 3 (a + 3 ^ k * x)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 x).sum := by
  induction k with
  | zero => intro a x ha; simp at ha; subst ha; simp
  | succ k ih =>
    intro a x ha
    have h1 : a + 3 ^ (k + 1) * x = a % 3 + 3 * (a / 3 + 3 ^ k * x) := by
      rw [pow_succ]; have := Nat.div_add_mod a 3; nlinarith
    have h2 : a / 3 < 3 ^ k := by
      rw [pow_succ] at ha; omega
    have h3 : a = a % 3 + 3 * (a / 3) := by omega
    rw [h1, s3_key _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ h2]
    conv_rhs => rw [h3, s3_key _ _ (Nat.mod_lt _ (by norm_num))]
    omega

private def rr (ω : List Bool) : ℕ :=
  Nat.ofDigits 3 (ω.flatMap fun x => bif x then [0, 1, 2] else [1, 2])

private theorem rr_nil : rr [] = 0 := by simp [rr]

private theorem rr_false (ω : List Bool) : rr (false :: ω) = 7 + 9 * rr ω := by
  simp [rr, Nat.ofDigits_cons]; ring

private theorem rr_true (ω : List Bool) : rr (true :: ω) = 21 + 27 * rr ω := by
  simp [rr, Nat.ofDigits_cons]; ring

private theorem inv (ω : List Bool) :
    (Nat.digits 3 (4 * rr ω + 3)).sum + (Nat.digits 3 (5 * rr ω + 4)).sum =
      (Nat.digits 3 (rr ω)).sum + 3 := by
  induction ω with
  | nil => rw [rr_nil]; decide
  | cons x ω ih =>
    cases x
    · rw [rr_false]
      have a1 := s3_add_mul 2 4 (4 * rr ω + 3) (by norm_num)
      have a2 := s3_add_mul 2 3 (5 * rr ω + 4) (by norm_num)
      have a3 := s3_add_mul 2 7 (rr ω) (by norm_num)
      have e1 : 4 * (7 + 9 * rr ω) + 3 = 4 + 3 ^ 2 * (4 * rr ω + 3) := by ring
      have e2 : 5 * (7 + 9 * rr ω) + 4 = 3 + 3 ^ 2 * (5 * rr ω + 4) := by ring
      have e3 : 7 + 9 * rr ω = 7 + 3 ^ 2 * rr ω := by ring
      rw [e1, e2, e3, a1, a2, a3]
      have : (Nat.digits 3 4).sum = 2 := by decide
      have : (Nat.digits 3 3).sum = 1 := by decide
      have : (Nat.digits 3 7).sum = 3 := by decide
      omega
    · rw [rr_true]
      have a1 := s3_add_mul 3 6 (4 * rr ω + 3) (by norm_num)
      have a2 := s3_add_mul 3 1 (5 * rr ω + 4) (by norm_num)
      have a3 := s3_add_mul 3 21 (rr ω) (by norm_num)
      have e1 : 4 * (21 + 27 * rr ω) + 3 = 6 + 3 ^ 3 * (4 * rr ω + 3) := by ring
      have e2 : 5 * (21 + 27 * rr ω) + 4 = 1 + 3 ^ 3 * (5 * rr ω + 4) := by ring
      have e3 : 21 + 27 * rr ω = 21 + 3 ^ 3 * rr ω := by ring
      rw [e1, e2, e3, a1, a2, a3]
      have : (Nat.digits 3 6).sum = 2 := by decide
      have : (Nat.digits 3 1).sum = 1 := by decide
      have : (Nat.digits 3 21).sum = 3 := by decide
      omega


/-- For `m` with ternary digits (least significant first) `112` followed by blocks `12` / `012`:
`v₃(C(9m, 4m)) = 2`.

Proof sketch (P3 §4): as for `F_16`, with multipliers `(4, 5)` in base 3. Head `112` goes
`(0,0,0) → (3,4,0)` with 2 carries; loops `12`, `012` return `(3,4,0) → (3,4,0)` with 0
carries; the flush from `(3,4,0)` costs 0. Through
`sub_one_mul_padicValNat_choose_add_digits` the claim reads
`s₃(4m) + s₃(5m) = s₃(9m) + 4 = s₃(m) + 4`. -/
theorem padicValNat_choose_F27 (ω : List Bool) :
    padicValNat 3
      ((9 * blockNum 3 [1, 1, 2] [1, 2] [0, 1, 2] ω).choose
        (4 * blockNum 3 [1, 1, 2] [1, 2] [0, 1, 2] ω)) = 2 := by
  have hm : blockNum 3 [1, 1, 2] [1, 2] [0, 1, 2] ω = 22 + 27 * rr ω := by
    simp [blockNum, rr, Nat.ofDigits_cons]; ring
  rw [hm]
  have hle : 4 * (22 + 27 * rr ω) ≤ 9 * (22 + 27 * rr ω) := by omega
  have L := sub_one_mul_padicValNat_choose_add_digits (p := 3) Nat.prime_three hle
  have e0 : 9 * (22 + 27 * rr ω) - 4 * (22 + 27 * rr ω) = 2 + 3 ^ 3 * (5 * rr ω + 4) := by
    omega
  have e9 : 9 * (22 + 27 * rr ω) = 0 + 3 ^ 2 * (22 + 27 * rr ω) := by ring
  have e4 : 4 * (22 + 27 * rr ω) = 7 + 3 ^ 3 * (4 * rr ω + 3) := by ring
  have e22 : 22 + 27 * rr ω = 22 + 3 ^ 3 * rr ω := by ring
  rw [e0] at L
  have f9 : (Nat.digits 3 (9 * (22 + 27 * rr ω))).sum = 4 + (Nat.digits 3 (rr ω)).sum := by
    rw [e9, s3_add_mul 2 0 (22 + 27 * rr ω) (by norm_num), e22,
      s3_add_mul 3 22 (rr ω) (by norm_num)]
    have : (Nat.digits 3 22).sum = 4 := by decide
    simp
  have f4 : (Nat.digits 3 (4 * (22 + 27 * rr ω))).sum =
      3 + (Nat.digits 3 (4 * rr ω + 3)).sum := by
    rw [e4, s3_add_mul 3 7 (4 * rr ω + 3) (by norm_num)]
    have : (Nat.digits 3 7).sum = 3 := by decide
    rw [this]
  have f5 : (Nat.digits 3 (2 + 3 ^ 3 * (5 * rr ω + 4))).sum =
      2 + (Nat.digits 3 (5 * rr ω + 4)).sum := by
    rw [s3_add_mul 3 2 (5 * rr ω + 4) (by norm_num)]
    have : (Nat.digits 3 2).sum = 2 := by decide
    rw [this]
  have I := inv ω
  rw [f9, f4, f5] at L
  omega

end Mathlab.Erdos700
