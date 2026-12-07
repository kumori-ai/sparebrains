import Mathlib

open scoped Nat
open scoped Real

/--
The expression $10x^2-x-24$ can be written as $(Ax-8)(Bx+3),$ where $A$ and $B$ are integers. What is $AB + B$? -/
theorem mathd_algebra_276 (a b : ℤ)
    (h₀ : ∀ x : ℝ, 10 * x ^ 2 - x - 24 = (a * x - 8) * (b * x + 3)) : a * b + b = 12 := by
  have h1 := h₀ 1
  have hm1 := h₀ (-1)
  have habR : (a : ℝ) * (b : ℝ) = 10 := by
    have h2 : 2 * ((a : ℝ) * (b : ℝ)) = 20 := by
      linear_combination -h1 - hm1
    linarith
  have hlinR : 3 * (a : ℝ) - 8 * (b : ℝ) = -1 := by
    have h2 : 2 * (3 * (a : ℝ) - 8 * (b : ℝ)) = -2 := by
      linear_combination -h1 + hm1
    linarith
  have hab : a * b = 10 := by
    exact_mod_cast habR
  have hlin : 3 * a - 8 * b = -1 := by
    exact_mod_cast hlinR
  have key : (b - 2) * (8 * b + 15) = 0 := by
    linear_combination -b * hlin + 3 * hab
  rcases mul_eq_zero.mp key with hb | hb
  · have hb2 : b = 2 := by omega
    subst hb2
    omega
  · exfalso
    omega
