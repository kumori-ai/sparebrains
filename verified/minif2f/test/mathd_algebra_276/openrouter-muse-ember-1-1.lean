import Mathlib

open scoped Nat
open scoped Real

/--
The expression $10x^2-x-24$ can be written as $(Ax-8)(Bx+3),$ where $A$ and $B$ are integers. What is $AB + B$? -/
theorem mathd_algebra_276 (a b : ℤ)
    (h₀ : ∀ x : ℝ, 10 * x ^ 2 - x - 24 = (a * x - 8) * (b * x + 3)) : a * b + b = 12 := by
  have h1 := h₀ 1
  have hm1 := h₀ (-1)
  ring_nf at h1 hm1
  have hab_real : (a : ℝ) * (b : ℝ) = 10 := by linarith
  have hlin_real : 3 * (a : ℝ) - 8 * (b : ℝ) = -1 := by linarith
  have hab_int : a * b = 10 := by exact_mod_cast hab_real
  have hlin_int : 3 * a - 8 * b = -1 := by exact_mod_cast hlin_real
  have hfact : (b - 2) * (8 * b + 15) = 0 := by
    linear_combination 3 * hab_int - b * hlin_int
  rcases mul_eq_zero.mp hfact with h | h
  · have hb : b = 2 := by omega
    omega
  · omega
