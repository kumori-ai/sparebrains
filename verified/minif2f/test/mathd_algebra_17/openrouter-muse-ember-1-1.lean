import Mathlib

open scoped Nat
open scoped Real

/-- Solve for $a$: $$\sqrt{4+\sqrt{16+16a}}+ \sqrt{1+\sqrt{1+a}} = 6.$$ -/
theorem mathd_algebra_17 (a : ℝ)
    (h₀ : Real.sqrt (4 + Real.sqrt (16 + 16 * a)) + Real.sqrt (1 + Real.sqrt (1 + a)) = 6) :
    a = 8 := by
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  by_cases ha : 0 ≤ 1 + a
  · set t := Real.sqrt (1 + a) with ht_def
    have ht_nonneg : 0 ≤ t := by
      rw [ht_def]
      exact Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 1 + a := by
      rw [ht_def]
      exact Real.sq_sqrt ha
    have h16 : Real.sqrt (16 + 16 * a) = 4 * t := by
      have heq : 16 + 16 * a = (4 * t) ^ 2 := by
        have h1 : (4 * t) ^ 2 = 16 * t ^ 2 := by ring
        rw [h1, ht_sq]
        ring
      rw [heq]
      exact Real.sqrt_sq (mul_nonneg (by norm_num) ht_nonneg)
    rw [h16] at h₀
    have h4 : Real.sqrt (4 + 4 * t) = 2 * Real.sqrt (1 + t) := by
      have heq : 4 + 4 * t = 4 * (1 + t) := by ring
      rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    rw [h4] at h₀
    set s := Real.sqrt (1 + t) with hs_def
    have hs_eq : s = 2 := by linarith [h₀]
    have hs_sq : s ^ 2 = 1 + t := by
      rw [hs_def]
      exact Real.sq_sqrt (by linarith [ht_nonneg])
    rw [hs_eq] at hs_sq
    have ht_eq : t = 3 := by
      norm_num at hs_sq
      linarith [hs_sq]
    rw [ht_eq] at ht_sq
    norm_num at ht_sq
    linarith [ht_sq]
  · push_neg at ha
    have h16le : 16 + 16 * a ≤ 0 := by linarith
    have h1le : 1 + a ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos h16le, Real.sqrt_eq_zero_of_nonpos h1le] at h₀
    simp only [add_zero] at h₀
    rw [hsqrt4, Real.sqrt_one] at h₀
    norm_num at h₀
