import Mathlib

open scoped Nat
open scoped Real

/--
Find the positive solution to \[ \frac 1{x^2-10x-29}+\frac1{x^2-10x-45}-\frac 2{x^2-10x-69}=0 \] -/
theorem aime_1990_p4 (x : ℝ) (h₀ : 0 < x) (h₁ : x ^ 2 - 10 * x - 29 ≠ 0)
    (h₂ : x ^ 2 - 10 * x - 45 ≠ 0) (h₃ : x ^ 2 - 10 * x - 69 ≠ 0)
    (h₄ : 1 / (x ^ 2 - 10 * x - 29) + 1 / (x ^ 2 - 10 * x - 45) - 2 / (x ^ 2 - 10 * x - 69) = 0) :
    x = 13 := by
  set A : ℝ := x ^ 2 - 10 * x - 29 with hA
  set B : ℝ := x ^ 2 - 10 * x - 45 with hB
  set C : ℝ := x ^ 2 - 10 * x - 69 with hC
  have hP : B * C + A * C - 2 * A * B = (1 / A + 1 / B - 2 / C) * (A * B * C) := by
    field_simp [h₁, h₂, h₃] <;> ring
  rw [h₄] at hP
  simp only [zero_mul] at hP
  rw [hA, hB, hC] at hP
  have ht : x ^ 2 - 10 * x - 39 = 0 := by linear_combination -hP / 64
  have hfact : (x - 13) * (x + 3) = 0 := by linear_combination ht
  rcases mul_eq_zero.mp hfact with h | h
  · linarith
  · linarith
