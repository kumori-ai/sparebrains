import Mathlib

/-- Mathematics in Lean, Chapter 3 §1 (Implication and the Universal Quantifier), exercise 1. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c03_s01_ex01 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε hε0 hε1 hx hy
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  have hy_nonneg : 0 ≤ |y| := abs_nonneg y
  rw [abs_mul]
  nlinarith [hx, hy, hx_nonneg, hy_nonneg, hε0, hε1]
