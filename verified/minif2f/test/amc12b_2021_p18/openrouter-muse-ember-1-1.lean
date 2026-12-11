import Mathlib

open scoped Nat
open scoped Real

/--
Let $z$ be a complex number satisfying $12\lvert z\rvert^2 = 2 \lvert z+2 \rvert ^2+\lvert z^2+1\rvert ^2+31.$ What is the value of $z+\frac{6}{z}?$


$\textbf{(A) }-2\qquad\textbf{(B) }-1\qquad\textbf{(C) }\frac{1}{2}\qquad\textbf{(D) }1\qquad\textbf{(E) }4$ -/
theorem amc12b_2021_p18 (z : ℂ)
    (h₀ : 12 * Complex.normSq z = 2 * Complex.normSq (z + 2) + Complex.normSq (z ^ 2 + 1) + 31) :
    z + 6 / z = -2 := by
  have hnorm : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hnorm2 : Complex.normSq (z + 2) = (z.re + 2) ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, pow_two]
  have hnorm3 : Complex.normSq (z ^ 2 + 1) =
      (z.re ^ 2 - z.im ^ 2 + 1) ^ 2 + (2 * z.re * z.im) ^ 2 := by
    simp [Complex.normSq_apply, pow_two]; ring
  rw [hnorm, hnorm2, hnorm3] at h₀
  have hkey : (z.re ^ 2 + z.im ^ 2 - 6) ^ 2 + 4 * (z.re + 1) ^ 2 = 0 := by
    linear_combination -h₀
  have hsqx : (z.re + 1) ^ 2 = 0 := by
    linarith [sq_nonneg (z.re ^ 2 + z.im ^ 2 - 6), sq_nonneg (z.re + 1)]
  have hx1 : z.re + 1 = 0 := by
    have h : (z.re + 1) * (z.re + 1) = 0 := by
      rw [← pow_two]
      exact hsqx
    rcases mul_eq_zero.mp h with h | h <;> exact h
  have hsqr : (z.re ^ 2 + z.im ^ 2 - 6) ^ 2 = 0 := by
    linarith [sq_nonneg (z.re ^ 2 + z.im ^ 2 - 6), sq_nonneg (z.re + 1)]
  have hr : z.re ^ 2 + z.im ^ 2 - 6 = 0 := by
    have h : (z.re ^ 2 + z.im ^ 2 - 6) * (z.re ^ 2 + z.im ^ 2 - 6) = 0 := by
      rw [← pow_two]
      exact hsqr
    rcases mul_eq_zero.mp h with h | h <;> exact h
  have hx : z.re = -1 := by linarith
  have hy2 : z.im ^ 2 = 5 := by
    rw [hx] at hr
    nlinarith [hr]
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0] at hx
    simp at hx
  have hquad : z ^ 2 + 2 * z + 6 = 0 := by
    rw [Complex.ext_iff]
    constructor
    · simp [pow_two]
      linear_combination (z.re + 1) * hx1 - hy2
    · simp [pow_two]
      linear_combination (2 * z.im) * hx1
  have hmul : (z + 6 / z) * z = (-2) * z := by
    rw [add_mul, div_mul_cancel₀ 6 hz]
    linear_combination hquad
  exact mul_right_cancel₀ hz hmul
