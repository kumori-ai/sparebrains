import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + (a - b) ≤ 1 := by
  have h₁ : a ≤ 1 := by
    nlinarith [sq_nonneg b, h₀]
  have h₂ : b ≥ -1 := by
    nlinarith [sq_nonneg a, h₀]
  have h₃ : (a - 1) * (b + 1) ≤ 0 := by
    have h₃₁ : a - 1 ≤ 0 := by linarith
    have h₃₂ : 0 ≤ b + 1 := by linarith
    nlinarith
  have h₄ : a * b + (a - b) - 1 = (a - 1) * (b + 1) := by
    ring
  linarith [h₃, h₄]
