module

public import Mathlib
public import Mathlab.Erdos700.Classify.Defs
public import Mathlab.Erdos700.Classify.Legendre

@[expose] public section

/-!
# The family `F_16`: exactly three carries in `3m + 5m` (base 2)

Step PC5 of `targets/erdos/700-classify/TARGET.md` (P3 §4.1–4.2, Proposition 4.3 and the trace
tables for head `1110`, loops `110` and `0110`).
-/

namespace Mathlab.Erdos700

private def ds (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma ds_two (b y : ℕ) (hb : b < 2) : ds (b + 2 * y) = b + ds y := by
  by_cases h : b + 2 * y = 0
  · have : b = 0 := by omega
    have : y = 0 := by omega
    subst_vars; simp [ds]
  · unfold ds
    rw [Nat.digits_add 2 (by norm_num) b y hb (by omega)]
    simp

private lemma ds_add (k : ℕ) : ∀ a n : ℕ, a < 2 ^ k → ds (a + 2 ^ k * n) = ds a + ds n := by
  induction k with
  | zero => intro a n h; have : a = 0 := by simpa using h
            subst this; simp [ds]
  | succ k ih =>
    intro a n h
    have e : a + 2 ^ (k+1) * n = a % 2 + 2 * (a / 2 + 2 ^ k * n) := by
      have : 2 ^ k * 2 * n = 2 * (2 ^ k * n) := by ring
      rw [pow_succ]; omega
    have e2 : a = a % 2 + 2 * (a / 2) := by omega
    rw [e, ds_two _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ (by rw [pow_succ] at h; omega)]
    conv_rhs => rw [e2, ds_two _ _ (Nat.mod_lt _ (by norm_num))]
    ring

private lemma inv (ω : List Bool) :
    ds (1 + 3 * Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0])) +
      ds (2 + 5 * Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0])) =
      ds (Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0])) + 2 := by
  induction ω with
  | nil => decide
  | cons x ω ih =>
    have key : ∀ (L : List ℕ) (T : ℕ), Nat.ofDigits 2 (L ++ ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) = Nat.ofDigits 2 L + 2 ^ L.length * Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) := fun L _ => Nat.ofDigits_append ..
    have hc : ∀ x : Bool, (x :: ω).flatMap (fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) = (bif x then [0, 1, 1, 0] else [1, 1, 0]) ++ ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0] := fun x => rfl
    rw [hc, key _ 0]
    generalize Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) = T at ih
    cases x
    · simp only [Bool.cond_false]
      have e1 : 1 + 3 * (Nat.ofDigits 2 [1, 1, 0] + 2 ^ [1, 1, 0].length * T) = 2 + 2 ^ 3 * (1 + 3 * T) := by
        norm_num [Nat.ofDigits]; ring
      have e2 : 2 + 5 * (Nat.ofDigits 2 [1, 1, 0] + 2 ^ [1, 1, 0].length * T) = 1 + 2 ^ 3 * (2 + 5 * T) := by
        norm_num [Nat.ofDigits]; ring
      have e3 : Nat.ofDigits 2 [1, 1, 0] + 2 ^ [1, 1, 0].length * T = 3 + 2 ^ 3 * T := by
        norm_num [Nat.ofDigits]
      rw [e1, e2, e3, ds_add 3 _ _ (by norm_num), ds_add 3 _ _ (by norm_num), ds_add 3 _ _ (by norm_num)]
      have : ds 2 = 1 := by decide
      have : ds 1 = 1 := by decide
      have : ds 3 = 2 := by decide
      omega
    · simp only [Bool.cond_true]
      have e1 : 1 + 3 * (Nat.ofDigits 2 [0, 1, 1, 0] + 2 ^ [0, 1, 1, 0].length * T) = 3 + 2 ^ 4 * (1 + 3 * T) := by
        norm_num [Nat.ofDigits]; ring
      have e2 : 2 + 5 * (Nat.ofDigits 2 [0, 1, 1, 0] + 2 ^ [0, 1, 1, 0].length * T) = 0 + 2 ^ 4 * (2 + 5 * T) := by
        norm_num [Nat.ofDigits]; ring
      have e3 : Nat.ofDigits 2 [0, 1, 1, 0] + 2 ^ [0, 1, 1, 0].length * T = 6 + 2 ^ 4 * T := by
        norm_num [Nat.ofDigits]
      rw [e1, e2, e3, ds_add 4 _ _ (by norm_num), ds_add 4 _ _ (by norm_num), ds_add 4 _ _ (by norm_num)]
      have : ds 0 = 0 := by decide
      have : ds 6 = 2 := by decide
      have : ds 3 = 2 := by decide
      omega

/-- For `m` with binary digits (least significant first) `1110` followed by blocks `110` /
`0110`: `v₂(C(8m, 3m)) = 3`.

Proof sketch (P3 §4): by `sub_one_mul_padicValNat_choose_add_digits` (or Mathlib's Kummer
theorem `padicValNat_choose`), the claim is `s₂(3m) + s₂(5m) = s₂(8m) + 3 = s₂(m) + 3`, or
equivalently that adding `3m` and `5m` in base 2 has exactly three carries. Run the transducer
of P3 §4.1 with state `(c, e, z)` = (carry of `3·`, carry of `5·`, carry of the addition):
head `1110` goes `(0,0,0) → (1,2,0)` with 3 carries, each loop `110`, `0110` returns
`(1,2,0) → (1,2,0)` with 0 carries, and flushing with zeros from `(1,2,0)` costs 0.
A workable Lean route: define the generalised quantity for a state and prove the one-digit
step (P3 Lemma 4.1) by induction on the word, generalising over the head as in
`blockNum b H A B (x :: ω) = blockNum b (H ++ block x) A B ω`; or prove by induction on `ω`
(appending blocks at the top, `Nat.ofDigits_append`) closed formulas for the digit sums of
`3m` and `5m`. All table rows are in P3 §4.2. -/
theorem padicValNat_choose_F16 (ω : List Bool) :
    padicValNat 2
      ((8 * blockNum 2 [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0] ω).choose
        (3 * blockNum 2 [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0] ω)) = 3 := by
  have hm : blockNum 2 [1, 1, 1, 0] [1, 1, 0] [0, 1, 1, 0] ω = 7 + 2 ^ 4 *
      Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) := by
    unfold blockNum
    rw [Nat.ofDigits_append]
    norm_num [Nat.ofDigits]
  generalize hT : Nat.ofDigits 2 (ω.flatMap fun x => bif x then [0, 1, 1, 0] else [1, 1, 0]) = T at hm
  have hI := inv ω
  rw [hT] at hI
  rw [hm]
  have h := sub_one_mul_padicValNat_choose_add_digits (p := 2) (n := 8 * (7 + 2 ^ 4 * T))
    (k := 3 * (7 + 2 ^ 4 * T)) Nat.prime_two (by omega)
  have e0 : 8 * (7 + 2 ^ 4 * T) - 3 * (7 + 2 ^ 4 * T) = 3 + 2 ^ 4 * (2 + 5 * T) := by ring_nf; omega
  have e1 : 3 * (7 + 2 ^ 4 * T) = 5 + 2 ^ 4 * (1 + 3 * T) := by ring
  have e2 : 8 * (7 + 2 ^ 4 * T) = 0 + 2 ^ 3 * (7 + 2 ^ 4 * T) := by ring
  generalize padicValNat 2 ((8 * (7 + 2 ^ 4 * T)).choose (3 * (7 + 2 ^ 4 * T))) = v at h ⊢
  rw [e0, e1, e2] at h
  change (2 - 1) * _ + ds _ = ds _ + ds _ at h
  rw [ds_add 3 _ _ (by norm_num), ds_add 4 _ _ (by norm_num), ds_add 4 _ _ (by norm_num),
    ds_add 4 _ _ (by norm_num)] at h
  have : ds 0 = 0 := by decide
  have : ds 7 = 3 := by decide
  have : ds 5 = 2 := by decide
  have : ds 3 = 2 := by decide
  omega

end Mathlab.Erdos700
