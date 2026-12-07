import Mathlib

open scoped Nat
open scoped Real

/-- Given $2^a = 32$ and $a^b = 125$ find $b^a$. -/
theorem mathd_algebra_756 (a b : ℝ) (h₀ : (2 : ℝ) ^ a = 32) (h₁ : a ^ b = 125) : b ^ a = 243 := by
  have h2_5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    have h : (2 : ℝ) ^ ((5 : ℕ) : ℝ) = 32 := by
      rw [Real.rpow_natCast]
      norm_num
    simpa using h
  have h5_3 : (5 : ℝ) ^ (3 : ℝ) = 125 := by
    have h : (5 : ℝ) ^ ((3 : ℕ) : ℝ) = 125 := by
      rw [Real.rpow_natCast]
      norm_num
    simpa using h
  have h3_5 : (3 : ℝ) ^ (5 : ℝ) = 243 := by
    have h : (3 : ℝ) ^ ((5 : ℕ) : ℝ) = 243 := by
      rw [Real.rpow_natCast]
      norm_num
    simpa using h
  have ha : a = 5 := by
    have hlog : Real.log ((2 : ℝ) ^ a) = Real.log ((2 : ℝ) ^ (5 : ℝ)) := by
      rw [h₀, h2_5]
    rw [Real.log_rpow (show (0 : ℝ) < 2 by norm_num) a,
      Real.log_rpow (show (0 : ℝ) < 2 by norm_num) (5 : ℝ)] at hlog
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    exact mul_right_cancel₀ hlog2 hlog
  have hb : b = 3 := by
    have hlog : Real.log ((5 : ℝ) ^ b) = Real.log ((5 : ℝ) ^ (3 : ℝ)) := by
      rw [ha] at h₁
      rw [h₁, h5_3]
    rw [Real.log_rpow (show (0 : ℝ) < 5 by norm_num) b,
      Real.log_rpow (show (0 : ℝ) < 5 by norm_num) (3 : ℝ)] at hlog
    have hlog5 : Real.log (5 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    exact mul_right_cancel₀ hlog5 hlog
  rw [ha, hb]
  exact h3_5
