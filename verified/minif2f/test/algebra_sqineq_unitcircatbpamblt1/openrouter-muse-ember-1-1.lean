import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + (a - b) ≤ 1 := by
  have h1 : (a - b - 1) ^ 2 = 2 * (1 - (a * b + (a - b))) := by
    linear_combination h₀
  have h2 : 0 ≤ (a - b - 1) ^ 2 := sq_nonneg _
  linarith
