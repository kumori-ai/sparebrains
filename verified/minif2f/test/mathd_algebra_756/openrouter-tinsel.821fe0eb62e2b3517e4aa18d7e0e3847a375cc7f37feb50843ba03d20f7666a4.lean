import Mathlib

open scoped Nat
open scoped Real

/-- Given $2^a = 32$ and $a^b = 125$ find $b^a$. -/
theorem mathd_algebra_756 (a b : ℝ) (h₀ : (2 : ℝ) ^ a = 32) (h₁ : a ^ b = 125) : b ^ a = 243 := by
  have h25 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h53 : (5 : ℝ) ^ (3 : ℝ) = 125 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h35 : (3 : ℝ) ^ (5 : ℝ) = 243 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have ha : a = 5 := by
    have h_eq : (2 : ℝ) ^ a = (2 : ℝ) ^ (5 : ℝ) := by
      rw [h₀, h25]
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num) a,
      Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num) (5 : ℝ)] at h_eq
    have h_log : Real.log 2 * a = Real.log 2 * 5 :=
      Real.exp_strictMono.injective h_eq
    have hlog_ne : Real.log 2 ≠ 0 :=
      ne_of_gt (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
    exact mul_left_cancel₀ hlog_ne h_log
  have hb : b = 3 := by
    have h₁' : (5 : ℝ) ^ b = 125 := by
      rw [← ha]
      exact h₁
    have h_eq : (5 : ℝ) ^ b = (5 : ℝ) ^ (3 : ℝ) := by
      rw [h₁', h53]
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 5 by norm_num) b,
      Real.rpow_def_of_pos (show (0 : ℝ) < 5 by norm_num) (3 : ℝ)] at h_eq
    have h_log : Real.log 5 * b = Real.log 5 * 3 :=
      Real.exp_strictMono.injective h_eq
    have hlog_ne : Real.log 5 ≠ 0 :=
      ne_of_gt (Real.log_pos (show (1 : ℝ) < 5 by norm_num))
    exact mul_left_cancel₀ hlog_ne h_log
  rw [hb, ha, h35]
