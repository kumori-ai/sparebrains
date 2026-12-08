import Mathlib

/-- Mathematics in Lean, Chapter 3 §1 (Implication and the Universal Quantifier), exercise 1. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c03_s01_ex01 :
    ∀ {x y ε : ℝ}, 0 < ε → ε ≤ 1 → |x| < ε → |y| < ε → |x * y| < ε := by
  intro x y ε hε0 hε1 hx hy
  rw [abs_mul]
  have hy1 : |y| < 1 := lt_of_lt_of_le hy hε1
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  by_cases hx0 : |x| = 0
  · rw [hx0, zero_mul]
    exact hε0
  · have hxpos : 0 < |x| := lt_of_le_of_ne' hx_nonneg hx0
    calc |x| * |y| < |x| * 1 := mul_lt_mul_of_pos_left hy1 hxpos
      _ = |x| := mul_one _
      _ < ε := hx
