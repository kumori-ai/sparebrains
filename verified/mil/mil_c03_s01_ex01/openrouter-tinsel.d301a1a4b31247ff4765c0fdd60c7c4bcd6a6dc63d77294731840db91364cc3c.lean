import Mathlib

/-- Mathematics in Lean, Chapter 3 §1 (Implication and the Universal Quantifier), exercise 1. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c03_s01_ex01 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε hε hε1 hx hy
  have hy1 : |y| < 1 := lt_of_lt_of_le hy hε1
  have h1 : 0 < ε * (1 - |y|) := mul_pos hε (sub_pos.mpr hy1)
  have h2 : 0 ≤ |y| * (ε - |x|) := mul_nonneg (abs_nonneg y) (sub_nonneg.mpr (le_of_lt hx))
  calc |x * y| = |x| * |y| := abs_mul x y
    _ = ε - (ε * (1 - |y|) + |y| * (ε - |x|)) := by ring
    _ < ε := by linarith
