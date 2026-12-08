import Mathlib

open scoped Nat
open scoped Real

/-- Evaluate $\left(\frac{i}{2}\right)^2$. -/
theorem mathd_algebra_302 : (Complex.I / 2) ^ 2 = -(1 / 4) := by
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have h2 : (2 : ℂ) ^ 2 = 4 := by ring
  rw [div_pow, hI, h2, neg_div]
