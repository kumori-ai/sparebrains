import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpabsamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + ‖a - b‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  have h1 : |a - b| ^ 2 = 1 - 2 * (a * b) := by
    rw [sq_abs]
    linear_combination h₀
  nlinarith [sq_nonneg (|a - b| - 1)]
