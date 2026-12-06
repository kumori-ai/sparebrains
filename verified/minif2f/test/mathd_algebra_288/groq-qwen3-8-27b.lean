import Mathlib

open scoped Nat
open scoped Real

/--
A point $(x,y)$ on the coordinate plane with both coordinates negative is a distance of 6 units from the $x$-axis. It is a distance of 15 units from the point $(8,3)$. It is a distance $\sqrt{n}$ from the origin. What is $n$? -/
theorem mathd_algebra_288 (x y : ℝ) (n : NNReal) (h₀ : x < 0 ∧ y < 0) (h₁ : abs y = 6)
    (h₂ : Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2) = 15)
    (h₃ : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt n) : n = 52 := by
  have hy : y = -6 := by
    have h_y_neg : y < 0 := h₀.2
    have h_abs : abs y = -y := abs_of_neg h_y_neg
    rw [h_abs] at h₁
    linarith
  have h_nonneg : 0 ≤ (x - 8) ^ 2 + (y - 3) ^ 2 := by positivity
  have h2_sq : (x - 8) ^ 2 + (y - 3) ^ 2 = 225 := by
    have : Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2) ^ 2 = (x - 8) ^ 2 + (y - 3) ^ 2 := by
      rw [Real.sq_sqrt h_nonneg]
    nlinarith [h₂]
  have h3 : (x - 8) ^ 2 = 144 := by
    rw [hy] at h2_sq
    norm_num at h2_sq
    linarith
  have hx : x = -4 := by
    have h_factor : (x - 8 - 12) * (x - 8 + 12) = 0 := by
      nlinarith
    have h_or : x - 8 - 12 = 0 ∨ x - 8 + 12 = 0 := by
      apply eq_zero_or_eq_zero_of_mul_eq_zero h_factor
    cases h_or with
    | inl h =>
      have hx20 : x = 20 := by linarith
      have h_contra : False := by linarith [h₀.1, hx20]
      exact False.elim h_contra
    | inr h =>
      linarith
  have h_n : x ^ 2 + y ^ 2 = 52 := by
    rw [hx, hy]
    norm_num
  have h_sqrt : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt 52 := by
    rw [h_n]
  have h4 : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt (n : ℝ) := by
    simpa using h₃
  rw [h_sqrt] at h4
  have h52_nonneg : 0 ≤ (52 : ℝ) := by norm_num
  have hn_nonneg : 0 ≤ (n : ℝ) := NNReal.coe_nonneg n
  have h_sq_eq : (Real.sqrt 52) ^ 2 = (Real.sqrt (n : ℝ)) ^ 2 := by rw [h4]
  have h52_sq : (Real.sqrt 52) ^ 2 = 52 := Real.sq_sqrt h52_nonneg
  have hn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_nonneg
  have : (52 : ℝ) = (n : ℝ) := by nlinarith [h_sq_eq, h52_sq, hn_sq]
  exact_mod_cast this.symm
