import Mathlib

open scoped Nat
open scoped Real

/-- Evaluate $\log_327$. -/
theorem mathd_algebra_484 : Real.log 27 / Real.log 3 = 3 := by
  have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have h27 : Real.log 27 = 3 * Real.log 3 := by
    have h : (27 : ℝ) = 3 ^ 3 := by norm_num
    rw [h, Real.log_pow]
    simp
  rw [h27, mul_div_assoc, div_self (ne_of_gt hlog), mul_one]
