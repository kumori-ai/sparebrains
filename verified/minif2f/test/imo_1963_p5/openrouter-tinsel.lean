import Mathlib

open scoped Nat
open scoped Real

/-- Prove that $\cos{\frac{\pi}{7}}-\cos{\frac{2\pi}{7}}+\cos{\frac{3\pi}{7}}=\frac{1}{2}$ -/
theorem imo_1963_p5 : Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2 := by
  have hprod : ∀ a b : ℝ, 2 * Real.sin a * Real.cos b = Real.sin (a + b) + Real.sin (a - b) := by
    intro a b
    rw [Real.sin_add, Real.sin_sub]
    ring
  have hpi : 0 < π := Real.pi_pos
  have hpos : 0 < π / 7 := by linarith
  have hlt : π / 7 < π := by linarith
  have hsin_ne : Real.sin (π / 7) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  have h4 : Real.sin (π / 7 + 3 * π / 7) = Real.sin (3 * π / 7) := by
    have heq : π / 7 + 3 * π / 7 = π - 3 * π / 7 := by ring
    rw [heq, Real.sin_pi_sub]
  have hkey : 2 * Real.sin (π / 7) *
      (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) =
      Real.sin (π / 7) := by
    have h1 := hprod (π / 7) (π / 7)
    have h2 := hprod (π / 7) (2 * π / 7)
    have h3 := hprod (π / 7) (3 * π / 7)
    have e1 : π / 7 + π / 7 = 2 * π / 7 := by ring
    have e2 : π / 7 - π / 7 = 0 := by ring
    have e3 : π / 7 + 2 * π / 7 = 3 * π / 7 := by ring
    have e4 : π / 7 - 2 * π / 7 = -(π / 7) := by ring
    have e5 : π / 7 - 3 * π / 7 = -(2 * π / 7) := by ring
    rw [e1, e2, Real.sin_zero] at h1
    rw [e3, e4, Real.sin_neg] at h2
    rw [e5, Real.sin_neg] at h3
    rw [h4] at h3
    linear_combination h1 - h2 + h3
  have htwo : 2 * (Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7)) = 1 := by
    apply mul_left_cancel₀ hsin_ne
    linear_combination hkey
  linarith
