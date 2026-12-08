import Mathlib

open scoped Nat
open scoped Real

/-- Prove that $\cos{\frac{\pi}{7}}-\cos{\frac{2\pi}{7}}+\cos{\frac{3\pi}{7}}=\frac{1}{2}$ -/
theorem imo_1963_p5 : Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hs_pos : 0 < Real.sin (π / 7) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [hpi]
    · linarith [hpi]
  have hs_ne : Real.sin (π / 7) ≠ 0 := ne_of_gt hs_pos
  have h4 : Real.sin (4 * π / 7) = Real.sin (3 * π / 7) := by
    have h_eq : 4 * π / 7 = π - 3 * π / 7 := by ring
    rw [h_eq, Real.sin_pi_sub]
  have t1 : 2 * Real.sin (π / 7) * Real.cos (π / 7) = Real.sin (2 * π / 7) := by
    have h := Real.sin_two_mul (π / 7)
    rw [show 2 * (π / 7) = 2 * π / 7 by ring] at h
    exact h.symm
  have t2 : 2 * Real.sin (π / 7) * Real.cos (2 * π / 7) =
      Real.sin (3 * π / 7) - Real.sin (π / 7) := by
    have hadd := Real.sin_add (π / 7) (2 * π / 7)
    have hsub := Real.sin_sub (π / 7) (2 * π / 7)
    rw [show π / 7 + 2 * π / 7 = 3 * π / 7 by ring] at hadd
    rw [show π / 7 - 2 * π / 7 = -(π / 7) by ring, Real.sin_neg] at hsub
    linear_combination -hadd - hsub
  have t3 : 2 * Real.sin (π / 7) * Real.cos (3 * π / 7) =
      Real.sin (4 * π / 7) - Real.sin (2 * π / 7) := by
    have hadd := Real.sin_add (π / 7) (3 * π / 7)
    have hsub := Real.sin_sub (π / 7) (3 * π / 7)
    rw [show π / 7 + 3 * π / 7 = 4 * π / 7 by ring] at hadd
    rw [show π / 7 - 3 * π / 7 = -(2 * π / 7) by ring, Real.sin_neg] at hsub
    linear_combination -hadd - hsub
  have key : 2 * Real.sin (π / 7) *
      (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) =
      Real.sin (π / 7) := by
    linear_combination t1 - t2 + t3 + h4
  have h2s_ne : 2 * Real.sin (π / 7) ≠ 0 :=
    mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hs_ne
  have key2 : 2 * Real.sin (π / 7) *
      (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) =
      2 * Real.sin (π / 7) * (1 / 2) := by
    rw [key]
    ring
  exact mul_left_cancel₀ h2s_ne key2
