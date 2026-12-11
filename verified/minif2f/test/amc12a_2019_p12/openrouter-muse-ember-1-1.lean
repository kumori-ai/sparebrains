import Mathlib

open scoped Nat
open scoped Real

/--
Positive real numbers $x \neq 1$ and $y \neq 1$ satisfy $\log_2{x} = \log_y{16}$ and $xy = 64$. What is $(\log_2{\tfrac{x}{y}})^2$?

$\textbf{(A) } \frac{25}{2} \qquad\textbf{(B) } 20 \qquad\textbf{(C) } \frac{45}{2} \qquad\textbf{(D) } 25 \qquad\textbf{(E) } 32$ -/
theorem amc12a_2019_p12 (x y : ℝ) (h₀ : x ≠ 1 ∧ y ≠ 1)
    (h₁ : Real.log x / Real.log 2 = Real.log 16 / Real.log y) (h₂ : x * y = 64) :
    (Real.log (x / y) / Real.log 2) ^ 2 = 20 := by
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at h₂
    simp at h₂
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy] at h₂
    simp at h₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    have h : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    have h : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
    rw [h, Real.log_pow]
    norm_num
  have hsum : Real.log x + Real.log y = 6 * Real.log 2 := by
    have h := congrArg Real.log h₂
    rw [Real.log_mul hx0 hy0, h64] at h
    exact h
  have hv_ne : Real.log y ≠ 0 := by
    intro hv
    rw [hv, div_zero] at h₁
    have hu : Real.log x = 0 := by
      rw [div_eq_zero_iff] at h₁
      cases h₁ with
      | inl h => exact h
      | inr h => exact absurd h hlog2_ne
    rw [hu, hv] at hsum
    simp at hsum
    have hc : Real.log 2 = 0 := by linarith
    exact hlog2_ne hc
  have hprod : Real.log x * Real.log y = 4 * (Real.log 2) ^ 2 := by
    rw [h16] at h₁
    have h := (div_eq_div_iff hlog2_ne hv_ne).mp h₁
    rw [h]
    ring
  have hsq : (Real.log x - Real.log y) ^ 2 = 20 * (Real.log 2) ^ 2 := by
    linear_combination (Real.log x + Real.log y + 6 * Real.log 2) * hsum - 4 * hprod
  rw [Real.log_div hx0 hy0, div_pow, hsq, mul_div_assoc,
    div_self (pow_ne_zero 2 hlog2_ne), mul_one]
