import Mathlib

open scoped Nat
open scoped Real

/-- Given $2^a = 32$ and $a^b = 125$ find $b^a$. -/
theorem mathd_algebra_756 (a b : ℝ) (h₀ : (2 : ℝ) ^ a = 32) (h₁ : a ^ b = 125) : b ^ a = 243 := by
  have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
    have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
    rw [h5, Real.rpow_natCast]
    norm_num
  have ha : a = 5 := by
    rcases lt_trichotomy a 5 with h | h | h
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h
      rw [h₀, h32] at hlt
      exact absurd hlt (lt_irrefl 32)
    · exact h
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h
      rw [h₀, h32] at hlt
      exact absurd hlt (lt_irrefl 32)
  have h125 : (5 : ℝ) ^ (3 : ℝ) = 125 := by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
    norm_num
  have hb : b = 3 := by
    rw [ha] at h₁
    rcases lt_trichotomy b 3 with h | h | h
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 5 by norm_num) h
      rw [h₁, h125] at hlt
      exact absurd hlt (lt_irrefl 125)
    · exact h
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 5 by norm_num) h
      rw [h₁, h125] at hlt
      exact absurd hlt (lt_irrefl 125)
  rw [ha, hb]
  have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h5, Real.rpow_natCast]
  norm_num
