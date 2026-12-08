import Mathlib

open scoped Nat
open scoped Real

theorem algebra_bleqa_apbon2msqrtableqambsqon8b (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) :
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  have ha : 0 < a := h₀.1
  have hb : 0 < b := h₀.2
  have hx : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hy : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hxy : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt h₁
  have hxa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hyb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have hsqrtab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hpos : (0 : ℝ) < 8 * (Real.sqrt b) ^ 2 := mul_pos (by norm_num) (pow_pos hy 2)
  have hdiff : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 3 * (Real.sqrt a + 3 * Real.sqrt b) := by
    apply mul_nonneg
    · exact pow_nonneg (sub_nonneg.mpr hxy) 3
    · linarith [hx.le, hy.le]
  have key : ((Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2) / 2 - Real.sqrt a * Real.sqrt b ≤
      ((Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2) ^ 2 / (8 * (Real.sqrt b) ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [hdiff]
  rw [hxa, hyb, ← hsqrtab] at key
  exact key
