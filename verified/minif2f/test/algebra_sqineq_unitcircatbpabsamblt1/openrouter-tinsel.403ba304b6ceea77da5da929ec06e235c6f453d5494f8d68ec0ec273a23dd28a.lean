import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpabsamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + ‖a - b‖ ≤ 1 := by
  have h1 : (0 : ℝ) ≤ 1 - a * b := by
    nlinarith [sq_nonneg (a - b)]
  have hsq : (a - b) ^ 2 ≤ (1 - a * b) ^ 2 := by
    have heq : (1 - a * b) ^ 2 = (a - b) ^ 2 + (a * b) ^ 2 := by
      linear_combination -h₀
    rw [heq]
    have hnonneg := sq_nonneg (a * b)
    linarith
  have habs : |a - b| ≤ 1 - a * b := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg h1] at h
    exact h
  rw [Real.norm_eq_abs]
  linarith
