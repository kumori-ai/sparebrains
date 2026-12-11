import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpabsamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + ‖a - b‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  have h_expand : (a - b) ^ 2 = 1 - 2 * (a * b) := by
    have h : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
    rw [h₀] at h
    exact h
  have h3 : 0 ≤ (|a - b| - 1) ^ 2 := sq_nonneg _
  have h4 : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
  have h5 : (|a - b| - 1) ^ 2 = |a - b| ^ 2 - 2 * |a - b| + 1 := by ring
  rw [h5, h4, h_expand] at h3
  linarith
