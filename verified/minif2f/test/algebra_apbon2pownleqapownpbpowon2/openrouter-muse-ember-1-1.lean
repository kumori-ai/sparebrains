import Mathlib

open scoped Nat
open scoped Real

theorem algebra_apbon2pownleqapownpbpowon2 (a b : ℝ) (n : ℕ) (h₀ : 0 < a ∧ 0 < b) (h₁ : 0 < n) :
    ((a + b) / 2) ^ n ≤ (a ^ n + b ^ n) / 2 := by
  obtain ⟨ha, hb⟩ := h₀
  induction n, h₁ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs : (0 : ℝ) ≤ (a + b) / 2 := by linarith
    have hprod : 0 ≤ (a ^ k - b ^ k) * (a - b) := by
      rcases le_total a b with hab | hab
      · have hpow : a ^ k ≤ b ^ k := by gcongr <;> first | positivity | assumption
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hpow : b ^ k ≤ a ^ k := by gcongr <;> first | positivity | assumption
        exact mul_nonneg (by linarith) (by linarith)
    have hkey : a ^ k * b + b ^ k * a ≤ a ^ k * a + b ^ k * b := by
      have hexp : (a ^ k - b ^ k) * (a - b) = a ^ k * a + b ^ k * b - (a ^ k * b + b ^ k * a) := by ring
      linarith
    have step1 : ((a + b) / 2) ^ (k + 1) ≤ ((a ^ k + b ^ k) / 2) * ((a + b) / 2) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih hs
    have step2 : ((a ^ k + b ^ k) / 2) * ((a + b) / 2) ≤ (a ^ (k + 1) + b ^ (k + 1)) / 2 := by
      rw [pow_succ a k, pow_succ b k]
      have hexp : ((a ^ k + b ^ k) / 2) * ((a + b) / 2)
          = (a ^ k * a + b ^ k * b + (a ^ k * b + b ^ k * a)) / 4 := by ring
      rw [hexp]
      linarith
    exact le_trans step1 step2
