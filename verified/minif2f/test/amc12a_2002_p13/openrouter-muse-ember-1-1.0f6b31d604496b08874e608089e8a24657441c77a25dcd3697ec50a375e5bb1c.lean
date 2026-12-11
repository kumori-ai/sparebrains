import Mathlib

open scoped Nat
open scoped Real

/--
Two different positive numbers $ a$ and $ b$ each differ from their reciprocals by 1. What is $ a +{} b$?
\[ \textbf{(A) } 1 \qquad \textbf{(B) } 2 \qquad \textbf{(C) } \sqrt {5} \qquad \textbf{(D) } \sqrt {6} \qquad \textbf{(E) } 3
\] -/
theorem amc12a_2002_p13 (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : a ≠ b) (h₂ : abs (a - 1 / a) = 1)
    (h₃ : abs (b - 1 / b) = 1) : a + b = Real.sqrt 5 := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    have h : Real.sqrt 1 < Real.sqrt 5 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at h
  have hs_pos : 0 < Real.sqrt 5 := by linarith
  have key : ∀ x : ℝ, 0 < x → abs (x - 1 / x) = 1 →
      x = (1 + Real.sqrt 5) / 2 ∨ x = (-1 + Real.sqrt 5) / 2 := by
    intro x hx hxabs
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [abs_eq (show (0 : ℝ) ≤ 1 by norm_num)] at hxabs
    rcases hxabs with h | h
    · -- x - 1/x = 1
      have eq1 : x ^ 2 - x - 1 = 0 := by
        have hmul : (x - 1 / x) * x = x := by rw [h]; ring
        have hmul2 : (x - 1 / x) * x = x ^ 2 - 1 := by
          rw [sub_mul, one_div_mul_cancel hx0]; ring
        linarith
      have hfact : (x - (1 + Real.sqrt 5) / 2) * (x - (1 - Real.sqrt 5) / 2) = 0 := by
        have hexp : (x - (1 + Real.sqrt 5) / 2) * (x - (1 - Real.sqrt 5) / 2)
            = x ^ 2 - x - 1 := by
          calc (x - (1 + Real.sqrt 5) / 2) * (x - (1 - Real.sqrt 5) / 2)
              = x ^ 2 - x + (1 - Real.sqrt 5 ^ 2) / 4 := by ring
            _ = x ^ 2 - x - 1 := by rw [hs2]; ring
        rw [hexp]; exact eq1
      rcases mul_eq_zero.mp hfact with h | h
      · left; linarith
      · exfalso
        have h2 : x = (1 - Real.sqrt 5) / 2 := by linarith
        rw [h2] at hx
        linarith
    · -- x - 1/x = -1
      have eq2 : x ^ 2 + x - 1 = 0 := by
        have hmul : (x - 1 / x) * x = -x := by rw [h]; ring
        have hmul2 : (x - 1 / x) * x = x ^ 2 - 1 := by
          rw [sub_mul, one_div_mul_cancel hx0]; ring
        linarith
      have hfact : (x - (-1 + Real.sqrt 5) / 2) * (x - (-1 - Real.sqrt 5) / 2) = 0 := by
        have hexp : (x - (-1 + Real.sqrt 5) / 2) * (x - (-1 - Real.sqrt 5) / 2)
            = x ^ 2 + x - 1 := by
          calc (x - (-1 + Real.sqrt 5) / 2) * (x - (-1 - Real.sqrt 5) / 2)
              = x ^ 2 + x + (1 - Real.sqrt 5 ^ 2) / 4 := by ring
            _ = x ^ 2 + x - 1 := by rw [hs2]; ring
        rw [hexp]; exact eq2
      rcases mul_eq_zero.mp hfact with h | h
      · right; linarith
      · exfalso
        have h2 : x = (-1 - Real.sqrt 5) / 2 := by linarith
        rw [h2] at hx
        linarith
  have ha_cases := key a h₀.1 h₂
  have hb_cases := key b h₀.2 h₃
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
  · exfalso; exact h₁ rfl
  · ring
  · ring
  · exfalso; exact h₁ rfl
