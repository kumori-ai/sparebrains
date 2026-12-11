import Mathlib

open scoped Nat
open scoped Real

theorem algebra_bleqa_apbon2msqrtableqambsqon8b (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) :
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  obtain ⟨ha, hb⟩ := h₀
  set x := Real.sqrt a with hx_def
  set y := Real.sqrt b with hy_def
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  have hypos : 0 < y := Real.sqrt_pos.mpr hb
  have hxpos : 0 < x := Real.sqrt_pos.mpr ha
  have hxy : y ≤ x := Real.sqrt_le_sqrt h₁
  have hsqrt : Real.sqrt (a * b) = x * y := Real.sqrt_mul ha.le b
  have hL : (a + b) / 2 - Real.sqrt (a * b) = (x - y) ^ 2 / 2 := by
    rw [hsqrt, ← hx2, ← hy2]
    ring
  have hR : (a - b) ^ 2 / (8 * b) = (x ^ 2 - y ^ 2) ^ 2 / (8 * y ^ 2) := by
    rw [← hx2, ← hy2]
  rw [hL, hR]
  have hden : (0 : ℝ) < 8 * y ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hdiff : 0 ≤ x - y := sub_nonneg.mpr hxy
  have hprod : 0 ≤ (x - y) ^ 3 * (x + 3 * y) := by
    apply mul_nonneg
    · exact pow_nonneg hdiff 3
    · linarith
  nlinarith [hprod]
