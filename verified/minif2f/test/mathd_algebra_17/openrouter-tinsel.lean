import Mathlib

open scoped Nat
open scoped Real

/-- Solve for $a$: $$\sqrt{4+\sqrt{16+16a}}+ \sqrt{1+\sqrt{1+a}} = 6.$$ -/
theorem mathd_algebra_17 (a : ℝ)
    (h₀ : Real.sqrt (4 + Real.sqrt (16 + 16 * a)) + Real.sqrt (1 + Real.sqrt (1 + a)) = 6) :
    a = 8 := by
  by_cases ha : 0 ≤ 1 + a
  · set t := Real.sqrt (1 + a) with ht_def
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 1 + a := Real.sq_sqrt ha
    have h16 : (4 * t) ^ 2 = 16 + 16 * a := by
      have h : (4 * t) ^ 2 = 16 * t ^ 2 := by ring
      rw [h, ht_sq]
      ring
    have hsqrt16 : Real.sqrt (16 + 16 * a) = 4 * t := by
      rw [← h16]
      exact Real.sqrt_sq (mul_nonneg (by norm_num) ht_nonneg)
    set s := Real.sqrt (1 + t) with hs_def
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
    have h4 : (2 * s) ^ 2 = 4 + 4 * t := by
      have h : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      rw [h, hs_sq]
      ring
    have hsqrt4 : Real.sqrt (4 + 4 * t) = 2 * s := by
      rw [← h4]
      exact Real.sqrt_sq (mul_nonneg (by norm_num) hs_nonneg)
    rw [hsqrt16, hsqrt4] at h₀
    have hs_eq : s = 2 := by linarith
    have ht_eq : t = 3 := by
      rw [hs_eq] at hs_sq
      norm_num at hs_sq
      linarith
    rw [ht_eq] at ht_sq
    norm_num at ht_sq
    linarith
  · push_neg at ha
    have h1 : Real.sqrt (1 + a) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt ha)
    have h2 : Real.sqrt (16 + 16 * a) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [h1, h2] at h₀
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      have h : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h]
      exact Real.sqrt_sq (by norm_num)
    simp only [add_zero, hsqrt4, Real.sqrt_one] at h₀
    norm_num at h₀
