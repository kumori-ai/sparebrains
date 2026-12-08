import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sqineq_unitcircatbpabsamblt1 (a b : ℝ) (h₀ : a ^ 2 + b ^ 2 = 1) :
    a * b + ‖a - b‖ ≤ 1 := by
  have hab : a * b ≤ 1 / 2 := by
    nlinarith [sq_nonneg (a - b)]
  by_cases h : b ≤ a
  · have hnorm : ‖a - b‖ = a - b := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ a - b by linarith)]
    rw [hnorm]
    by_contra hcon
    push_neg at hcon
    have hY : 0 < 1 - a * b + (a - b) := by linarith
    have hneg : 1 - a * b - (a - b) < 0 := by linarith
    have hprod : (1 - a * b - (a - b)) * (1 - a * b + (a - b)) = (a * b) ^ 2 := by
      linear_combination -h₀
    have hlt : (1 - a * b - (a - b)) * (1 - a * b + (a - b)) < 0 :=
      mul_neg_of_neg_of_pos hneg hY
    rw [hprod] at hlt
    exact not_lt_of_ge (sq_nonneg (a * b)) hlt
  · have hlt_ab : a < b := not_le.mp h
    have hnorm : ‖a - b‖ = b - a := by
      rw [Real.norm_eq_abs, abs_of_nonpos (show a - b ≤ (0 : ℝ) by linarith), neg_sub]
    rw [hnorm]
    by_contra hcon
    push_neg at hcon
    have hY : 0 < 1 - a * b + (b - a) := by linarith
    have hneg : 1 - a * b - (b - a) < 0 := by linarith
    have hprod : (1 - a * b - (b - a)) * (1 - a * b + (b - a)) = (a * b) ^ 2 := by
      linear_combination -h₀
    have hlt : (1 - a * b - (b - a)) * (1 - a * b + (b - a)) < 0 :=
      mul_neg_of_neg_of_pos hneg hY
    rw [hprod] at hlt
    exact not_lt_of_ge (sq_nonneg (a * b)) hlt
