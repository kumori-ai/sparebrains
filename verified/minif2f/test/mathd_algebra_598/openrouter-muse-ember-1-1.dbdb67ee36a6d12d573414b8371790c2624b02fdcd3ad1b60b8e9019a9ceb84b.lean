import Mathlib

open scoped Nat
open scoped Real

/--
Suppose that  $4^{a}=5$, $5^{b}=6$, $6^{c}=7,$ and  $7^{d}=8$. What is $a\cdot b\cdot c\cdot d$? -/
theorem mathd_algebra_598 (a b c d : ℝ) (h₁ : (4 : ℝ) ^ a = 5) (h₂ : (5 : ℝ) ^ b = 6)
    (h₃ : (6 : ℝ) ^ c = 7) (h₄ : (7 : ℝ) ^ d = 8) : a * b * c * d = 3 / 2 := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have e1 : a * Real.log 4 = Real.log 5 := by
    have h := congrArg Real.log h₁
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  have e2 : b * Real.log 5 = Real.log 6 := by
    have h := congrArg Real.log h₂
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at h
    exact h
  have e3 : c * Real.log 6 = Real.log 7 := by
    have h := congrArg Real.log h₃
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 6)] at h
    exact h
  have e4 : d * Real.log 7 = Real.log 8 := by
    have h := congrArg Real.log h₄
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7)] at h
    exact h
  have hprod : (a * b * c * d) * (Real.log 4 * Real.log 5 * Real.log 6 * Real.log 7)
      = Real.log 5 * Real.log 6 * Real.log 7 * Real.log 8 := by
    calc (a * b * c * d) * (Real.log 4 * Real.log 5 * Real.log 6 * Real.log 7)
        = (a * Real.log 4) * (b * Real.log 5) * (c * Real.log 6) * (d * Real.log 7) := by ring
      _ = Real.log 5 * Real.log 6 * Real.log 7 * Real.log 8 := by rw [e1, e2, e3, e4]
  have hne567 : Real.log 5 * Real.log 6 * Real.log 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt hlog5) (ne_of_gt hlog6)) (ne_of_gt hlog7)
  have step1 : (a * b * c * d) * Real.log 4 = Real.log 8 := by
    apply mul_right_cancel₀ hne567
    linear_combination hprod
  have hlog84 : Real.log 8 = 3 / 2 * Real.log 4 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    simp only [h8, h4, Real.log_pow]
    push_cast
    ring
  have step2 : (a * b * c * d) * Real.log 4 = (3 / 2) * Real.log 4 := by
    rw [step1, hlog84]
  exact mul_right_cancel₀ (ne_of_gt hlog4) step2
