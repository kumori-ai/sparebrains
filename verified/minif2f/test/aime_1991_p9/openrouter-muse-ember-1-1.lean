import Mathlib

open scoped Nat
open scoped Real

/--
Suppose that $\sec x+\tan x=\frac{22}7$ and that $\csc x+\cot x=\frac mn,$ where $\frac mn$ is in lowest terms.  Find $m+n.$ -/
theorem aime_1991_p9 (x : ℝ) (m : ℚ) (h₀ : 1 / Real.cos x + Real.tan x = 22 / 7)
    (h₁ : 1 / Real.sin x + 1 / Real.tan x = m) : ↑m.den + m.num = 44 := by
  set c := Real.cos x with hc_def
  set s := Real.sin x with hs_def
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have htan : Real.tan x = s / c := Real.tan_eq_sin_div_cos x
  have hc_ne : c ≠ 0 := by
    intro hc
    rw [htan, hc] at h₀
    simp at h₀
    norm_num at h₀
  have h_eq : 1 + s = 22 / 7 * c := by
    have h : (1 + s) / c = 22 / 7 := by
      rw [add_div]
      rw [htan] at h₀
      exact h₀
    exact (div_eq_iff hc_ne).mp h
  have hfact : (1 - s) * (1 + s) = c ^ 2 := by
    calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
    _ = c ^ 2 := by linarith [hsc]
  rw [h_eq] at hfact
  have hc_eq : c = 22 / 7 * (1 - s) := by
    have h : (1 - s) * (22 / 7) * c = c * c := by
      calc (1 - s) * (22 / 7) * c = (1 - s) * (22 / 7 * c) := by ring
      _ = c ^ 2 := hfact
      _ = c * c := by ring
    have h2 := mul_right_cancel₀ hc_ne h
    rw [← h2]
    ring
  have hs_val : s = 435 / 533 := by
    rw [hc_eq] at h_eq
    linarith [h_eq]
  have hc_val : c = 308 / 533 := by
    rw [hc_eq, hs_val]
    norm_num
  have hm_real : (m : ℝ) = 29 / 15 := by
    have h := h₁
    rw [htan, hs_val, hc_val] at h
    norm_num at h
    linarith [h]
  have hm : m = 29 / 15 := by
    have h : (m : ℝ) = ((29 / 15 : ℚ) : ℝ) := by
      push_cast
      exact hm_real
    exact_mod_cast h
  rw [hm]
  norm_num
