import Mathlib

open scoped Nat
open scoped Real

/--
Two different positive numbers $ a$ and $ b$ each differ from their reciprocals by 1. What is $ a +{} b$?
\[ \textbf{(A) } 1 \qquad \textbf{(B) } 2 \qquad \textbf{(C) } \sqrt {5} \qquad \textbf{(D) } \sqrt {6} \qquad \textbf{(E) } 3
\] -/
theorem amc12a_2002_p13 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : a ≠ b) (h₂ : abs (a - 1 / a) = 1)
    (h₃ : abs (b - 1 / b) = 1) : a + b = Real.sqrt 5 := by
  obtain ⟨ha_pos, hb_pos⟩ := h₀
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
    simpa using h
  have key1 : ∀ x : ℝ, 0 < x → x - 1 / x = 1 → 2 * x - 1 = Real.sqrt 5 := by
    intro x hx hx_eq
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have h1 : x * (1 / x) = 1 := mul_one_div_cancel hx_ne
    have hquad : x ^ 2 - x - 1 = 0 := by
      have h_id : x * (x - 1 / x - 1) = x ^ 2 - x - 1 := by
        calc x * (x - 1 / x - 1) = x * x - x * (1 / x) - x * 1 := by ring
          _ = x ^ 2 - x - 1 := by rw [h1]; ring
      have hz : x * (x - 1 / x - 1) = 0 := by rw [hx_eq]; norm_num
      rw [h_id] at hz
      exact hz
    have hsq : (2 * x - 1) ^ 2 = 5 := by
      have h_id2 : (2 * x - 1) ^ 2 = 4 * (x ^ 2 - x - 1) + 5 := by ring
      rw [hquad] at h_id2
      linarith
    have hsq_sqrt : (2 * x - 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
      rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt) with h | h
    · exact h
    · exfalso
      linarith
  have key2 : ∀ x : ℝ, 0 < x → x - 1 / x = -1 → 2 * x + 1 = Real.sqrt 5 := by
    intro x hx hx_eq
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have h1 : x * (1 / x) = 1 := mul_one_div_cancel hx_ne
    have hquad : x ^ 2 + x - 1 = 0 := by
      have h_id : x * (x - 1 / x + 1) = x ^ 2 + x - 1 := by
        calc x * (x - 1 / x + 1) = x * x - x * (1 / x) + x * 1 := by ring
          _ = x ^ 2 + x - 1 := by rw [h1]; ring
      have hz : x * (x - 1 / x + 1) = 0 := by rw [hx_eq]; norm_num
      rw [h_id] at hz
      exact hz
    have hsq : (2 * x + 1) ^ 2 = 5 := by
      have h_id2 : (2 * x + 1) ^ 2 = 4 * (x ^ 2 + x - 1) + 5 := by ring
      rw [hquad] at h_id2
      linarith
    have hsq_sqrt : (2 * x + 1) ^ 2 = (Real.sqrt 5) ^ 2 := by
      rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt) with h | h
    · exact h
    · exfalso
      linarith
  have ha_cases := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp h₂
  have hb_cases := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp h₃
  rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
  · have ha' := key1 a ha_pos ha
    have hb' := key1 b hb_pos hb
    exfalso
    apply h₁
    linarith
  · have ha' := key1 a ha_pos ha
    have hb' := key2 b hb_pos hb
    linarith
  · have ha' := key2 a ha_pos ha
    have hb' := key1 b hb_pos hb
    linarith
  · have ha' := key2 a ha_pos ha
    have hb' := key2 b hb_pos hb
    exfalso
    apply h₁
    linarith
