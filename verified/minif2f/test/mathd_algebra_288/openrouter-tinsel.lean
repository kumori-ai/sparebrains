import Mathlib

open scoped Nat
open scoped Real

/--
A point $(x,y)$ on the coordinate plane with both coordinates negative is a distance of 6 units from the $x$-axis. It is a distance of 15 units from the point $(8,3)$. It is a distance $\sqrt{n}$ from the origin. What is $n$? -/
theorem mathd_algebra_288 (x y : ℝ) (n : NNReal) (h₀ : x < 0 ∧ y < 0) (h₁ : abs y = 6)
    (h₂ : Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2) = 15)
    (h₃ : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt n) : n = 52 := by
  have hy : y = -6 := by
    rw [abs_of_neg h₀.2] at h₁
    linarith
  have h2sq : (x - 8) ^ 2 + (y - 3) ^ 2 = 225 := by
    have hnn : (0 : ℝ) ≤ (x - 8) ^ 2 + (y - 3) ^ 2 := by positivity
    have hsq : (Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2)) ^ 2 = (15 : ℝ) ^ 2 := by
      rw [h₂]
    rw [Real.sq_sqrt hnn] at hsq
    linarith [hsq]
  have hx2 : (x - 8) ^ 2 = 144 := by
    rw [hy] at h2sq
    linarith [h2sq]
  have hx : x = -4 := by
    have hfact : (x - 20) * (x + 4) = 0 := by
      have heq : (x - 20) * (x + 4) = (x - 8) ^ 2 - 144 := by ring
      rw [heq, hx2]
      norm_num
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith
  have h3sq : x ^ 2 + y ^ 2 = (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ x ^ 2 + y ^ 2 := by positivity
    have hnn2 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hsq : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [h₃]
    rw [Real.sq_sqrt hnn, Real.sq_sqrt hnn2] at hsq
    exact hsq
  have hn : (n : ℝ) = 52 := by
    rw [hx, hy] at h3sq
    linarith [h3sq]
  exact_mod_cast hn
