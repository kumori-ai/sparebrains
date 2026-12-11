import Mathlib

open scoped Nat
open scoped Real

theorem induction_11div10tonmn1ton (n : ℕ) : 11 ∣ 10 ^ n - (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨10 * k + (-1 : ℤ) ^ n, ?_⟩
    have hk' : (10 : ℤ) ^ n = 11 * k + (-1 : ℤ) ^ n := by linear_combination hk
    simp only [pow_succ]
    rw [hk']
    ring
