import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_fxeq4powxp6powxp9powx_f2powmdvdf2pown (m n : ℕ) (f : ℕ → ℕ)
    (h₀ : ∀ x, f x = 4 ^ x + 6 ^ x + 9 ^ x) (h₁ : 0 < m ∧ 0 < n) (h₂ : m ≤ n) :
    f (2 ^ m) ∣ f (2 ^ n) := by
  obtain ⟨hm, hn⟩ := h₁
  rw [h₀, h₀]
  set a := 2 ^ m with ha
  set d := n - m with hd
  set t := 2 ^ d with ht
  set p := 2 ^ a with hp
  set q := 3 ^ a with hq
  have hmn : m + d = n := by omega
  have hexp : 2 ^ n = a * t := by rw [ha, ht, ← pow_add, hmn]
  rw [hexp]
  have h4 : 4 ^ a = p ^ 2 := by
    have e1 : (4 : ℕ) ^ a = 2 ^ (2 * a) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have e2 : p ^ 2 = 2 ^ (2 * a) := by
      rw [hp, ← pow_mul, mul_comm a 2]
    rw [e1, e2]
  have h9 : 9 ^ a = q ^ 2 := by
    have e1 : (9 : ℕ) ^ a = 3 ^ (2 * a) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    have e2 : q ^ 2 = 3 ^ (2 * a) := by
      rw [hq, ← pow_mul, mul_comm a 2]
    rw [e1, e2]
  have h6 : 6 ^ a = p * q := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow, hp, hq]
  have h4t : 4 ^ (a * t) = p ^ (2 * t) := by
    rw [pow_mul, h4, ← pow_mul]
  have h9t : 9 ^ (a * t) = q ^ (2 * t) := by
    rw [pow_mul, h9, ← pow_mul]
  have h6t : 6 ^ (a * t) = (p * q) ^ t := by
    rw [pow_mul, h6]
  rw [h4, h6, h9, h4t, h6t, h9t]
  have key : ∀ k : ℕ, ((p ^ 2 + p * q + q ^ 2 : ℕ) : ℤ) ∣
      ((p ^ (2 * 2 ^ k) + (p * q) ^ (2 ^ k) + q ^ (2 * 2 ^ k) : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, pow_one]
      exact dvd_refl _
    | succ k ih =>
      have hs : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have h1 : ((p ^ (2 * 2 ^ (k + 1)) + (p * q) ^ (2 ^ (k + 1)) +
            q ^ (2 * 2 ^ (k + 1)) : ℕ) : ℤ)
          = ((p : ℤ) ^ (2 ^ k)) ^ 4 + ((p : ℤ) ^ (2 ^ k)) ^ 2 * ((q : ℤ) ^ (2 ^ k)) ^ 2 +
            ((q : ℤ) ^ (2 ^ k)) ^ 4 := by
        push_cast
        rw [hs]
        have ep : (p : ℤ) ^ (2 * (2 ^ k * 2)) = ((p : ℤ) ^ (2 ^ k)) ^ 4 := by
          have e : 2 * (2 ^ k * 2) = 2 ^ k * 4 := by ring
          rw [e, pow_mul]
        have eq' : (q : ℤ) ^ (2 * (2 ^ k * 2)) = ((q : ℤ) ^ (2 ^ k)) ^ 4 := by
          have e : 2 * (2 ^ k * 2) = 2 ^ k * 4 := by ring
          rw [e, pow_mul]
        have em : ((p : ℤ) * (q : ℤ)) ^ (2 ^ k * 2) =
            ((p : ℤ) ^ (2 ^ k)) ^ 2 * ((q : ℤ) ^ (2 ^ k)) ^ 2 := by
          rw [pow_mul, mul_pow, mul_pow]
        rw [ep, eq', em]
      have h2 : ((p ^ (2 * 2 ^ k) + (p * q) ^ (2 ^ k) + q ^ (2 * 2 ^ k) : ℕ) : ℤ)
          = ((p : ℤ) ^ (2 ^ k)) ^ 2 + ((p : ℤ) ^ (2 ^ k)) * ((q : ℤ) ^ (2 ^ k)) +
            ((q : ℤ) ^ (2 ^ k)) ^ 2 := by
        push_cast
        have ep : (p : ℤ) ^ (2 * 2 ^ k) = ((p : ℤ) ^ (2 ^ k)) ^ 2 := by
          have e : 2 * 2 ^ k = 2 ^ k * 2 := by ring
          rw [e, pow_mul]
        have eq' : (q : ℤ) ^ (2 * 2 ^ k) = ((q : ℤ) ^ (2 ^ k)) ^ 2 := by
          have e : 2 * 2 ^ k = 2 ^ k * 2 := by ring
          rw [e, pow_mul]
        have em : ((p : ℤ) * (q : ℤ)) ^ (2 ^ k) =
            ((p : ℤ) ^ (2 ^ k)) * ((q : ℤ) ^ (2 ^ k)) := mul_pow _ _ _
        rw [ep, eq', em]
      exact dvd_trans ih (by
        rw [h2, h1]
        exact ⟨((p : ℤ) ^ (2 ^ k)) ^ 2 - ((p : ℤ) ^ (2 ^ k)) * ((q : ℤ) ^ (2 ^ k)) +
          ((q : ℤ) ^ (2 ^ k)) ^ 2, by ring⟩)
  have hk := key d
  rw [← ht] at hk
  exact_mod_cast hk
