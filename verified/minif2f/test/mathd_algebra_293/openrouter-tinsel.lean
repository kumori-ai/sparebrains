import Mathlib

open scoped Nat
open scoped Real

/--
Calculate $\sqrt{60x} \cdot \sqrt{12x} \cdot \sqrt{63x}$ . Express your answer in simplest radical form in terms of $x$.

Note: When entering a square root with more than one character, you must use parentheses or brackets.  For example, you should enter $\sqrt{14}$ as "sqrt(14)" or "sqrt{14}". -/
theorem mathd_algebra_293 (x : NNReal) :
    Real.sqrt (60 * x) * Real.sqrt (12 * x) * Real.sqrt (63 * x) = 36 * x * Real.sqrt (35 * x) := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := x.2
  have h1 : (0 : ℝ) ≤ 60 * (x : ℝ) := mul_nonneg (by norm_num) hx
  have h2 : (0 : ℝ) ≤ 60 * (x : ℝ) * (12 * (x : ℝ)) :=
    mul_nonneg h1 (mul_nonneg (by norm_num) hx)
  have h3 : (0 : ℝ) ≤ 36 * (x : ℝ) := mul_nonneg (by norm_num) hx
  have h4 : (0 : ℝ) ≤ (36 * (x : ℝ)) ^ 2 := pow_nonneg h3 2
  rw [← Real.sqrt_mul h1, ← Real.sqrt_mul h2, ← Real.sqrt_sq h3, ← Real.sqrt_mul h4]
  congr 1
  ring
