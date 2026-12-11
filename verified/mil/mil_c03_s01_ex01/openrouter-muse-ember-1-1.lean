import Mathlib

/-- Mathematics in Lean, Chapter 3 §1 (Implication and the Universal Quantifier), exercise 1. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c03_s01_ex01 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε hε hε1 hx hy
  rw [abs_mul]
  have hy1 : (0 : ℝ) < 1 - |y| := by linarith
  have h1 : 0 < ε * (1 - |y|) := mul_pos hε hy1
  have h2 : 0 ≤ |y| * (ε - |x|) := mul_nonneg (abs_nonneg y) (by linarith)
  nlinarith [h1, h2]
