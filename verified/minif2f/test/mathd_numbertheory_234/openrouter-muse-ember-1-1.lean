import Mathlib

open scoped Nat
open scoped Real

/--
When the two-digit integer $``\text{AB}"$ is cubed, the value is $912,\!673$. What is $A + B$? -/
theorem mathd_numbertheory_234 (a b : ℕ) (h₀ : 1 ≤ a ∧ a ≤ 9 ∧ b ≤ 9)
    (h₁ : (10 * a + b) ^ 3 = 912673) : a + b = 16 := by
  obtain ⟨ha1, ha2, hb⟩ := h₀
  have hb0 : 0 ≤ b := Nat.zero_le b
  interval_cases a <;> interval_cases b <;> norm_num at h₁ <;> norm_num
