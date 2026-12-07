import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpabsamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + ‖a - b‖ ≤ 1 := by
  have hnorm : ‖a - b‖ = |a - b| := Real.norm_eq_abs _
  rw [hnorm]
  have h_nonneg : 0 ≤ (|a - b| - 1) ^ 2 := sq_nonneg _
  have h_expand : (|a - b| - 1) ^ 2 = (a - b) ^ 2 - 2 * |a - b| + 1 := by
    have h1 : (|a - b| - 1) ^ 2 = |a - b| ^ 2 - 2 * |a - b| + 1 := by ring
    rw [h1, sq_abs]
  have h3 : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
  linarith
