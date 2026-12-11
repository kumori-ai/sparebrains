import Mathlib

open scoped Nat
open scoped Real

/--
Calculate $\sqrt{60x} \cdot \sqrt{12x} \cdot \sqrt{63x}$ . Express your answer in simplest radical form in terms of $x$.

Note: When entering a square root with more than one character, you must use parentheses or brackets.  For example, you should enter $\sqrt{14}$ as "sqrt(14)" or "sqrt{14}". -/
theorem mathd_algebra_293 (x : NNReal) :
    Real.sqrt (60 * x) * Real.sqrt (12 * x) * Real.sqrt (63 * x) = 36 * x * Real.sqrt (35 * x) := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := x.2
  push_cast
  have h60 : (0 : ℝ) ≤ 60 * (x : ℝ) := by positivity
  have h36 : (0 : ℝ) ≤ 36 * (x : ℝ) := by positivity
  rw [← Real.sqrt_mul h60,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (60 * (x : ℝ)) * (12 * (x : ℝ)))]
  conv_rhs => rw [← Real.sqrt_sq h36,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (36 * (x : ℝ)) ^ 2)]
  congr 1
  ring
