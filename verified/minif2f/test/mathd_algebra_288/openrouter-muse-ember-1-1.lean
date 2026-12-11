import Mathlib

open scoped Nat
open scoped Real

/--
A point $(x,y)$ on the coordinate plane with both coordinates negative is a distance of 6 units from the $x$-axis. It is a distance of 15 units from the point $(8,3)$. It is a distance $\sqrt{n}$ from the origin. What is $n$? -/
theorem mathd_algebra_288 (x y : ℝ) (n : NNReal) (h₀ : x < 0 ∧ y < 0) (h₁ : abs y = 6)
    (h₂ : Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2) = 15)
    (h₃ : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt n) : n = 52 := by
  obtain ⟨hx_neg, hy_neg⟩ := h₀
  have hy : y = -6 := by
    rw [abs_of_neg hy_neg] at h₁
    linarith
  have hnonneg : 0 ≤ (x - 8) ^ 2 + (y - 3) ^ 2 := by positivity
  have hsq : (x - 8) ^ 2 + (y - 3) ^ 2 = 225 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h₂
    rw [Real.sq_sqrt hnonneg] at h
    linarith
  have hx_sq : (x - 8) ^ 2 = 144 := by
    rw [hy] at hsq
    linear_combination hsq
  have hfact : (x - 8 - 12) * (x - 8 + 12) = 0 := by
    linear_combination hx_sq
  have hx : x = -4 := by
    rcases mul_eq_zero.mp hfact with h | h
    · exfalso; linarith
    · linarith
  have hsum : x ^ 2 + y ^ 2 = 52 := by
    rw [hx, hy]; norm_num
  have hn_real : (n : ℝ) = 52 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h₃
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + y ^ 2),
      Real.sq_sqrt (NNReal.coe_nonneg n), hsum] at h
    exact h.symm
  have hn52 : (n : ℝ) = ((52 : NNReal) : ℝ) := by
    push_cast
    exact hn_real
  exact NNReal.coe_injective hn52
