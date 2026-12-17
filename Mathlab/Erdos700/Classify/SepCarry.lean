module

public import Mathlib

@[expose] public section

/-!
# Separated powers: no carry in `m + (r-1)m`

Step PA1 of `targets/erdos/700-classify/TARGET.md` (P1 Lemma 4, with Lemma 1).
-/

namespace Mathlab.Erdos700

private lemma sep_bound {l G r : ℕ} (hl : 1 ≤ l) (hrl : r + 1 ≤ l ^ G) :
    ∀ E : Finset ℕ, (∀ e ∈ E, ∀ e' ∈ E, e < e' → e + G ≤ e') →
      ∀ B, (∀ e ∈ E, e + G ≤ B) → r * ∑ e ∈ E, l ^ e < l ^ B := by
  intro E
  induction E using Finset.induction_on_max with
  | empty => intro _ B _; simp; exact pow_pos hl B
  | insert f s hf ih =>
    intro hE B hB
    have hfs : f ∉ s := fun h => lt_irrefl _ (hf f h)
    have h1 : r * ∑ e ∈ s, l ^ e < l ^ f := by
      apply ih
      · intro e he e' he' h
        exact hE e (Finset.mem_insert_of_mem he) e' (Finset.mem_insert_of_mem he') h
      · intro e he
        exact hE e (Finset.mem_insert_of_mem he) f (Finset.mem_insert_self _ _) (hf e he)
    rw [Finset.sum_insert hfs, mul_add]
    have h2 : l ^ (f + G) ≤ l ^ B := Nat.pow_le_pow_right hl (hB f (Finset.mem_insert_self _ _))
    have h3 : (r + 1) * l ^ f ≤ l ^ G * l ^ f := Nat.mul_le_mul_right _ hrl
    rw [pow_add] at h2
    nlinarith

private lemma sep_mod {l G a : ℕ} (hl : l.Prime) (hlr : ¬ l ∣ a + 1) (hrl : a + 2 ≤ l ^ G) :
    ∀ E : Finset ℕ, (∀ e ∈ E, ∀ e' ∈ E, e < e' → e + G ≤ e') →
      ∀ i, (∑ e ∈ E, l ^ e) % l ^ i + (a * ∑ e ∈ E, l ^ e) % l ^ i < l ^ i := by
  have hl1 : 1 ≤ l := hl.one_lt.le
  intro E
  induction E using Finset.induction_on_max with
  | empty => intro _ i; simp [hl.pos]
  | insert f s hf ih =>
    intro hE i
    have hfs : f ∉ s := fun h => lt_irrefl _ (hf f h)
    have hEs : ∀ e ∈ s, ∀ e' ∈ s, e < e' → e + G ≤ e' := fun e he e' he' h =>
      hE e (Finset.mem_insert_of_mem he) e' (Finset.mem_insert_of_mem he') h
    have hb : (a + 1) * ∑ e ∈ s, l ^ e < l ^ f :=
      sep_bound hl1 (by omega) s hEs f (fun e he =>
        hE e (Finset.mem_insert_of_mem he) f (Finset.mem_insert_self _ _) (hf e he))
    have hs : ∑ e ∈ insert f s, l ^ e = (∑ e ∈ s, l ^ e) + l ^ f := by
      rw [Finset.sum_insert hfs, add_comm]
    rw [hs]
    set M := ∑ e ∈ s, l ^ e with hM
    by_cases hif : i ≤ f
    · obtain ⟨c, hc⟩ : l ^ i ∣ l ^ f := pow_dvd_pow l hif
      have e1 : (M + l ^ f) % l ^ i = M % l ^ i := by rw [hc]; exact Nat.add_mul_mod_self_left _ _ _
      have e2 : (a * (M + l ^ f)) % l ^ i = (a * M) % l ^ i := by
        rw [mul_add, hc, ← mul_assoc, mul_comm a (l ^ i), mul_assoc]
        exact Nat.add_mul_mod_self_left _ _ _
      rw [e1, e2]; exact ih hEs i
    · obtain ⟨j, rfl⟩ : ∃ j, i = f + j := ⟨i - f, by omega⟩
      have hj : 0 < j := by omega
      have hY : 0 < l ^ j := pow_pos hl.pos j
      have hX : 0 < l ^ f := pow_pos hl.pos f
      have hcj : a % l ^ j + 1 < l ^ j := by
        have h1 := Nat.mod_lt a hY
        by_contra hcon
        have heq : a % l ^ j + 1 = l ^ j := by omega
        apply hlr
        refine Dvd.dvd.trans (dvd_pow_self l hj.ne') ⟨1 + a / l ^ j, ?_⟩
        have := Nat.mod_add_div a (l ^ j)
        rw [mul_add, mul_one]
        nlinarith
      set c := a % l ^ j with hcdef
      set q := a / l ^ j with hq
      have haq : a = c + l ^ j * q := (Nat.mod_add_div a (l ^ j)).symm
      have hMl : M < l ^ f := by nlinarith
      have hpow : l ^ (f + j) = l ^ f * l ^ j := pow_add _ _ _
      have hlt : (a + 1) * M + (c + 1) * l ^ f < l ^ f * l ^ j := by nlinarith
      have e1 : (M + l ^ f) % l ^ (f + j) = M + l ^ f := Nat.mod_eq_of_lt (by rw [hpow]; nlinarith)
      have e2 : (a * (M + l ^ f)) % l ^ (f + j) = a * M + c * l ^ f := by
        have h4 : a * l ^ f = c * l ^ f + l ^ (f + j) * q := by
          rw [hpow]; nth_rewrite 1 [haq]; ring
        have : a * (M + l ^ f) = (a * M + c * l ^ f) + l ^ (f + j) * q := by
          rw [mul_add, h4]; ring
        rw [this, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by rw [hpow]; nlinarith)
      rw [e1, e2, hpow]; nlinarith

/-- Let `l` be prime, `l ∤ r`, `1 ≤ r ≤ l^G`, and `m = ∑_{e ∈ E} l^e` with any two elements of
`E` at distance `≥ G`. Then `l ∤ C(rm, m)`, i.e. `v_l(C(rm, m)) = 0`.

Proof sketch (P1 Lemma 4): the base-`l` digits of `r - 1 < l^G` are `ρ_0, …, ρ_{G-1}` with
`ρ_0 ≤ l - 2` (else `l ∣ r`). `(r-1)m = ∑_{e ∈ E} ∑_{t < G} ρ_t l^(e+t)` and `(e, t) ↦ e + t`
is injective on `E × range G`, so this is the base-`l` expansion of `(r-1)m`; `m` has digit `1`
exactly at the positions in `E`. Position by position the digit sum is `≤ 1 + ρ_0 ≤ l - 1` on
`E` and `≤ l - 1` elsewhere, so there is no carry. In Lean: Mathlib's Kummer theorem
`padicValNat_choose : k ≤ n → Nat.log p n < b → padicValNat p (n.choose k) =
  #{i ∈ Finset.Ico 1 b | p ^ i ≤ k % p ^ i + (n - k) % p ^ i}` reduces the claim to
`m % l^i + ((r-1)m) % l^i < l^i` for all `i ≥ 1`; or use Lucas
(`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) by strong induction on `max E`,
removing the lowest digit. `r = 1` is trivial (`Nat.choose_self`). -/
theorem padicValNat_choose_separated {l r G : ℕ} (hl : l.Prime) (hlr : ¬ l ∣ r) (hr : 1 ≤ r)
    (hG : r ≤ l ^ G) (E : Finset ℕ) (hE : ∀ e ∈ E, ∀ e' ∈ E, e < e' → e + G ≤ e') :
    padicValNat l ((r * ∑ e ∈ E, l ^ e).choose (∑ e ∈ E, l ^ e)) = 0 := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  by_cases hr1 : r = 1
  · subst hr1; rw [Nat.padicValNat_def]; simp
  have hG1 : 1 ≤ G := by
    by_contra h
    have : G = 0 := by omega
    subst this; simp at hG; omega
  have hrlt : r < l ^ G := lt_of_le_of_ne hG (by
    rintro h; apply hlr; rw [h]; exact dvd_pow_self l (by omega))
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
  have hmod := sep_mod (G := G) hl hlr (by omega) E hE
  have hle : ∑ e ∈ E, l ^ e ≤ (a + 1) * ∑ e ∈ E, l ^ e := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.padicValNat_def, multiplicity_choose hle (Nat.lt_succ_self _)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have : (a + 1) * ∑ e ∈ E, l ^ e - ∑ e ∈ E, l ^ e = a * ∑ e ∈ E, l ^ e := by
    rw [add_mul, one_mul]; omega
  rw [this]
  have := hmod i
  omega

end Mathlab.Erdos700
