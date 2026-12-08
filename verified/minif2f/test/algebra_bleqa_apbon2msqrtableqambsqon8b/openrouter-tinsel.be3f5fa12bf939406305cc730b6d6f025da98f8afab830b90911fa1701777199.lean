import Mathlib

open scoped Nat
open scoped Real

theorem algebra_bleqa_apbon2msqrtableqambsqon8b (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) :
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  obtain ⟨ha, hb⟩ := h₀
  set x := Real.sqrt a with hx_def
  set y := Real.sqrt b with hy_def
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg a
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg b
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hb
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  have hxy : y ≤ x := Real.sqrt_le_sqrt h₁
  have hsqrt : Real.sqrt (a * b) = x * y := Real.sqrt_mul ha.le b
  rw [hsqrt, ← hx2, ← hy2]
  have hkey : 4 * y ^ 2 ≤ (x + y) ^ 2 := by
    have hprod : (0 : ℝ) ≤ (x - y) * (x + 3 * y) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
    nlinarith [hprod]
  have e1 : (x ^ 2 + y ^ 2) / 2 - x * y = (x - y) ^ 2 / 2 := by ring
  have e2 : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
  rw [e1, e2]
  have hy2pos : (0 : ℝ) < y ^ 2 := pow_pos hy_pos 2
  have hpos8 : (0 : ℝ) < 8 * y ^ 2 := by linarith
  rw [le_div_iff₀ hpos8]
  have heq : (x - y) ^ 2 / 2 * (8 * y ^ 2) = (x - y) ^ 2 * (4 * y ^ 2) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hkey (sq_nonneg (x - y))
