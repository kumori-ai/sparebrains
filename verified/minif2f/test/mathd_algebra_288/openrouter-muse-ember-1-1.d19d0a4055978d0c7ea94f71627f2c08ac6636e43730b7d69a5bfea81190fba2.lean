import Mathlib

open scoped Nat
open scoped Real

/--
A point $(x,y)$ on the coordinate plane with both coordinates negative is a distance of 6 units from the $x$-axis. It is a distance of 15 units from the point $(8,3)$. It is a distance $\sqrt{n}$ from the origin. What is $n$? -/
theorem mathd_algebra_288 (x y : ℝ) (n : NNReal) (h₀ : x < 0 ∧ y < 0) (h₁ : abs y = 6)
    (h₂ : Real.sqrt ((x - 8) ^ 2 + (y - 3) ^ 2) = 15)
    (h₃ : Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt n) : n = 52 := by
  obtain ⟨hx_neg, hy_neg⟩ := h₀
  have hy_eq : y = -6 := by
    have h := (abs_eq (show (0 : ℝ) ≤ 6 by norm_num)).mp h₁
    rcases h with h | h
    · linarith
    · exact h
  have hsq : (x - 8) ^ 2 + (y - 3) ^ 2 = 225 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h₂
    rw [Real.sq_sqrt (by positivity)] at h
    norm_num at h
    exact h
  have hx8 : (x - 8) ^ 2 = 144 := by
    have hy3 : (y - 3) ^ 2 = 81 := by
      rw [hy_eq]
      norm_num
    linarith
  have habs : |x - 8| = 12 := by
    have h1 : Real.sqrt ((x - 8) ^ 2) = 12 := by
      rw [hx8]
      rw [show (144 : ℝ) = (12 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [Real.sqrt_sq_eq_abs] at h1
  have hx_eq : x = -4 := by
    have h := (abs_eq (show (0 : ℝ) ≤ 12 by norm_num)).mp habs
    rcases h with h | h
    · linarith
    · linarith
  have h52 : x ^ 2 + y ^ 2 = 52 := by
    rw [hx_eq, hy_eq]
    norm_num
  have hn_real : (n : ℝ) = 52 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h₃
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (NNReal.coe_nonneg n)] at h
    rw [h52] at h
    exact h.symm
  exact_mod_cast hn_real
