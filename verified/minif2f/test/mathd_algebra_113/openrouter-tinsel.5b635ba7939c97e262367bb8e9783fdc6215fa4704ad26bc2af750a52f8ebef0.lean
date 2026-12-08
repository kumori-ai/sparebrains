import Mathlib

open scoped Nat
open scoped Real

/-- What value of $x$ will give the minimum value for $x^2- 14x + 3$? -/
theorem mathd_algebra_113 (x : ℝ) : x ^ 2 - 14 * x + 3 ≥ 7 ^ 2 - 14 * 7 + 3 := by
  have h : (0 : ℝ) ≤ (x - 7) ^ 2 := sq_nonneg _
  have heq : x ^ 2 - 14 * x + 3 = (x - 7) ^ 2 + (7 ^ 2 - 14 * 7 + 3) := by ring
  rw [heq]
  exact le_add_of_nonneg_left h
