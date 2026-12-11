import Mathlib

open scoped Nat
open scoped Real

/--
The graphs of $y=x^4$ and $y=5x^2-6$ intersect at four points with $x$-coordinates $\pm \sqrt{m}$ and $\pm \sqrt{n}$, where $m > n$. What is $m-n$? -/
theorem mathd_algebra_156 (x y : ℝ) (f g : ℝ → ℝ) (h₀ : ∀ t, f t = t ^ 4)
    (h₁ : ∀ t, g t = 5 * t ^ 2 - 6) (h₂ : f x = g x) (h₃ : f y = g y) (h₄ : x ^ 2 < y ^ 2) :
    y ^ 2 - x ^ 2 = 1 := by
  have hx : x ^ 4 = 5 * x ^ 2 - 6 := by
    rw [h₀ x, h₁ x] at h₂
    exact h₂
  have hy : y ^ 4 = 5 * y ^ 2 - 6 := by
    rw [h₀ y, h₁ y] at h₃
    exact h₃
  have hxf : (x ^ 2 - 2) * (x ^ 2 - 3) = 0 := by
    have h : (x ^ 2 - 2) * (x ^ 2 - 3) = x ^ 4 - 5 * x ^ 2 + 6 := by ring
    rw [h, hx]; ring
  have hyf : (y ^ 2 - 2) * (y ^ 2 - 3) = 0 := by
    have h : (y ^ 2 - 2) * (y ^ 2 - 3) = y ^ 4 - 5 * y ^ 2 + 6 := by ring
    rw [h, hy]; ring
  rcases mul_eq_zero.mp hxf with hx2 | hx3
  · rcases mul_eq_zero.mp hyf with hy2 | hy3
    · have hx2' : x ^ 2 = 2 := by linarith
      have hy2' : y ^ 2 = 2 := by linarith
      rw [hx2', hy2'] at h₄
      norm_num at h₄
    · have hx2' : x ^ 2 = 2 := by linarith
      have hy3' : y ^ 2 = 3 := by linarith
      rw [hx2', hy3']
      norm_num
  · rcases mul_eq_zero.mp hyf with hy2 | hy3
    · have hx3' : x ^ 2 = 3 := by linarith
      have hy2' : y ^ 2 = 2 := by linarith
      rw [hx3', hy2'] at h₄
      norm_num at h₄
    · have hx3' : x ^ 2 = 3 := by linarith
      have hy3' : y ^ 2 = 3 := by linarith
      rw [hx3', hy3'] at h₄
      norm_num at h₄
