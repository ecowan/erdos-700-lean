module

public import Mathlib

@[expose] public section

/-!
# Wagstaff bridge: a prime `q > 3` with `3q = 2^j + 1` has `j` prime

Statement 2 of `targets/erdos/700-families/TARGET.md`.
-/

namespace Mathlab.Erdos700

/-- If `q > 3` is prime and `3q = 2^j + 1` then `j` is prime.

Proof sketch.
1. `2 ≤ j`: `j = 0` gives `3q = 2`, `j = 1` gives `3q = 3`; both `omega` (after `simp at h`).
2. `j` is odd: if `j = 2t` then `2^j = 4^t ≡ 1 (mod 3)` (`pow_mul`, `Nat.pow_mod`), so
   `2^j + 1 ≡ 2 (mod 3)`, contradicting `3 ∣ 3q`.
3. Suppose `j` is not prime. With `2 ≤ j`, `Nat.not_prime_iff_exists_mul_eq`-style lemmas
   (or `Nat.exists_dvd_of_not_prime2 : 2 ≤ n → ¬ n.Prime → ∃ m, m ∣ n ∧ 2 ≤ m ∧ m < n`) give
   `j = a * b` with `2 ≤ a < j`; `a`, `b` are odd since `j` is (`Nat.odd_mul`).
4. `Odd.nat_add_dvd_pow_add_pow (x y : ℕ) {n : ℕ} (hn : Odd n) : x + y ∣ x ^ n + y ^ n` at
   `x = 2 ^ a`, `y = 1`, `n = b` gives `2^a + 1 ∣ (2^a)^b + 1^b = 2^j + 1 = 3q`
   (`pow_mul`, `one_pow`).
5. `3 ∣ 2^a + 1` since `a` is odd (same lemma with `x = 2`, `y = 1`, `n = a`); write
   `2^a + 1 = 3e`, so `e ∣ q` (`Nat.dvd_of_mul_dvd_mul_left`). `a ≥ 3` (odd, `≥ 2`) gives
   `2^a ≥ 8`, `e ≥ 3`; `hq.eq_one_or_self_of_dvd e` then gives `e = q`, so `2^a = 2^j`, and
   `Nat.pow_right_injective (le_refl 2)` gives `a = j`, contradicting `a < j`. -/
theorem prime_of_three_mul_prime_eq_two_pow_add_one {q j : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (h : 3 * q = 2 ^ j + 1) : j.Prime := by
  have hj2 : 2 ≤ j := by
    rcases j with _ | _ | j
    · simp at h; omega
    · simp at h; omega
    · omega
  have hodd : Odd j := by
    rcases Nat.even_or_odd j with ⟨t, ht⟩ | ho
    · exfalso
      have : 2 ^ j = 4 ^ t := by rw [ht, ← two_mul, pow_mul]; norm_num
      have h4 : 4 ^ t % 3 = 1 := by
        rw [Nat.pow_mod]; norm_num
      omega
    · exact ho
  by_contra hnp
  obtain ⟨a, hab, ha2, haj⟩ := Nat.exists_dvd_of_not_prime2 hj2 hnp
  obtain ⟨b, hb⟩ := hab
  have hao : Odd a := (Nat.odd_mul.mp (hb ▸ hodd)).1
  have hbo : Odd b := (Nat.odd_mul.mp (hb ▸ hodd)).2
  have h1 : 2 ^ a + 1 ∣ 3 * q := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ a) 1 hbo
    rw [← pow_mul, one_pow, ← hb] at this
    rw [h]; exact this
  have h2 : 2 + 1 ∣ 2 ^ a + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hao
    simpa using this
  obtain ⟨e, he⟩ := h2
  have ha3 : 3 ≤ a := by
    rcases hao with ⟨k, hk⟩; omega
  have h8 : 8 ≤ 2 ^ a := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
  have he3 : 3 ≤ e := by omega
  have heq : e ∣ q := by
    rw [he] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3) h1
  rcases hq.eq_one_or_self_of_dvd e heq with h | h
  · omega
  · subst h
    have : 2 ^ a = 2 ^ j := by omega
    have := Nat.pow_right_injective (le_refl 2) this
    omega

end Mathlab.Erdos700
