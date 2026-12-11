import Mathlib

open scoped Nat
open scoped Real

/-- Prove that $\cos{\frac{\pi}{7}}-\cos{\frac{2\pi}{7}}+\cos{\frac{3\pi}{7}}=\frac{1}{2}$ -/
theorem imo_1963_p5 : Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hsin_ne : Real.sin (π / 7) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith
  have key : ∀ a b : ℝ, 2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) := by
    intro a b
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hA := key (π / 7) (π / 7)
  have hB := key (π / 7) (2 * π / 7)
  have hC := key (π / 7) (3 * π / 7)
  have s1 : (π / 7 : ℝ) + π / 7 = 2 * π / 7 := by ring
  have s2 : (π / 7 : ℝ) + 2 * π / 7 = 3 * π / 7 := by ring
  have s3 : (π / 7 : ℝ) + 3 * π / 7 = 4 * π / 7 := by ring
  have d2 : (π / 7 : ℝ) - 2 * π / 7 = -(π / 7) := by ring
  have d3 : (π / 7 : ℝ) - 3 * π / 7 = -(2 * π / 7) := by ring
  rw [s1, sub_self, Real.sin_zero, add_zero] at hA
  rw [s2, d2, Real.sin_neg] at hB
  rw [s3, d3, Real.sin_neg] at hC
  have hsin4 : Real.sin (4 * π / 7) = Real.sin (3 * π / 7) := by
    have h : (4 * π / 7 : ℝ) = π - 3 * π / 7 := by ring
    rw [h, Real.sin_pi_sub]
  have hmul : 2 * Real.sin (π / 7) *
      (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) = Real.sin (π / 7) := by
    calc 2 * Real.sin (π / 7) *
          (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7))
        = 2 * Real.sin (π / 7) * Real.cos (π / 7)
          - 2 * Real.sin (π / 7) * Real.cos (2 * π / 7)
          + 2 * Real.sin (π / 7) * Real.cos (3 * π / 7) := by ring
      _ = Real.sin (2 * π / 7)
          - (Real.sin (3 * π / 7) + -Real.sin (π / 7))
          + (Real.sin (4 * π / 7) + -Real.sin (2 * π / 7)) := by rw [hA, hB, hC]
      _ = Real.sin (π / 7) := by rw [hsin4]; ring
  have hcancel : Real.sin (π / 7) *
      (2 * (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)))
      = Real.sin (π / 7) * 1 := by
    rw [mul_one]
    have heq : Real.sin (π / 7) *
        (2 * (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)))
        = 2 * Real.sin (π / 7) *
          (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) := by ring
    rw [heq, hmul]
  have h2 := mul_left_cancel₀ hsin_ne hcancel
  linarith
