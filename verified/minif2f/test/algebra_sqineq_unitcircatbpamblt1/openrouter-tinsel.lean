import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + (a - b) ≤ 1 := by
  have h : (1 : ℝ) - (a * b + (a - b)) = 1 / 2 * (a - b - 1) ^ 2 := by
    have h1 : (a - b - 1) ^ 2 = (a ^ 2 + b ^ 2) - 2 * a * b - 2 * a + 2 * b + 1 := by ring
    rw [h1, h₀]
    ring
  have hnonneg : (0 : ℝ) ≤ 1 / 2 * (a - b - 1) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith
