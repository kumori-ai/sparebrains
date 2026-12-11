import Mathlib

open scoped Nat
open scoped Real

/-- Prove that $\cos{\frac{\pi}{7}}-\cos{\frac{2\pi}{7}}+\cos{\frac{3\pi}{7}}=\frac{1}{2}$ -/
theorem imo_1963_p5 : Real.cos (π / 7) - Real.cos (2 * π / 7) + Real.cos (3 * π / 7) = 1 / 2 := by
  set θ : ℝ := π / 7 with hθ
  have g2 : 2 * π / 7 = 2 * θ := by
    rw [hθ]
    ring
  have g3 : 3 * π / 7 = 3 * θ := by
    rw [hθ]
    ring
  rw [g2, g3]
  have key : ∀ x y : ℝ, 2 * Real.sin x * Real.cos y = Real.sin (x + y) - Real.sin (y - x) := by
    intro x y
    rw [Real.sin_add, Real.sin_sub]
    ring
  have e1 := key θ θ
  have e2 := key θ (2 * θ)
  have e3 := key θ (3 * θ)
  have a1 : θ + θ = 2 * θ := by ring
  have a0 : θ - θ = 0 := by ring
  have a2 : θ + 2 * θ = 3 * θ := by ring
  have a3 : 2 * θ - θ = θ := by ring
  have a4 : θ + 3 * θ = 4 * θ := by ring
  have a5 : 3 * θ - θ = 2 * θ := by ring
  rw [a1, a0, Real.sin_zero] at e1
  rw [a2, a3] at e2
  rw [a4, a5] at e3
  have hsin43 : Real.sin (4 * θ) = Real.sin (3 * θ) := by
    have h4 : 4 * θ = π - 3 * θ := by
      rw [hθ]
      ring
    rw [h4, Real.sin_pi_sub]
  have hmul : 2 * Real.sin θ * (Real.cos θ - Real.cos (2 * θ) + Real.cos (3 * θ)) = Real.sin θ := by
    linear_combination e1 - e2 + e3 + hsin43
  have hs_pos : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ]
      exact div_pos Real.pi_pos (by norm_num)
    · rw [hθ]
      have hpi := Real.pi_pos
      linarith
  have hs_ne : Real.sin θ ≠ 0 := ne_of_gt hs_pos
  have hzero : Real.sin θ * (2 * (Real.cos θ - Real.cos (2 * θ) + Real.cos (3 * θ)) - 1) = 0 := by
    linear_combination hmul
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h hs_ne
  · linarith
