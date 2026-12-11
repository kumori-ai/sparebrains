import Mathlib

open scoped Nat
open scoped Real

/--
Suppose that  $4^{a}=5$, $5^{b}=6$, $6^{c}=7,$ and  $7^{d}=8$. What is $a\cdot b\cdot c\cdot d$? -/
theorem mathd_algebra_598 (a b c d : ℝ) (h₁ : (4 : ℝ) ^ a = 5) (h₂ : (5 : ℝ) ^ b = 6)
    (h₃ : (6 : ℝ) ^ c = 7) (h₄ : (7 : ℝ) ^ d = 8) : a * b * c * d = 3 / 2 := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog4 : Real.log 4 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog5 : Real.log 5 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog6 : Real.log 6 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog7 : Real.log 7 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have ha : a * Real.log 4 = Real.log 5 := by
    have h := congrArg Real.log h₁
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  have hb : b * Real.log 5 = Real.log 6 := by
    have h := congrArg Real.log h₂
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 5)] at h
    exact h
  have hc : c * Real.log 6 = Real.log 7 := by
    have h := congrArg Real.log h₃
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 6)] at h
    exact h
  have hd : d * Real.log 7 = Real.log 8 := by
    have h := congrArg Real.log h₄
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7)] at h
    exact h
  have ha_eq : a = Real.log 5 / Real.log 4 := by
    rw [eq_div_iff hlog4]
    exact ha
  have hb_eq : b = Real.log 6 / Real.log 5 := by
    rw [eq_div_iff hlog5]
    exact hb
  have hc_eq : c = Real.log 7 / Real.log 6 := by
    rw [eq_div_iff hlog6]
    exact hc
  have hd_eq : d = Real.log 8 / Real.log 7 := by
    rw [eq_div_iff hlog7]
    exact hd
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h, Real.log_pow] <;> push_cast <;> ring
  have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow] <;> push_cast <;> ring
  have hprod : a * b * c * d = Real.log 8 / Real.log 4 := by
    rw [ha_eq, hb_eq, hc_eq, hd_eq]
    field_simp [hlog4, hlog5, hlog6, hlog7] <;> ring
  rw [hprod, hlog8, hlog4eq]
  field_simp [hlog2] <;> ring
