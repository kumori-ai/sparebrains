import Mathlib

open scoped Nat
open scoped Real

theorem algebra_bleqa_apbon2msqrtableqambsqon8b (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) :
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  obtain ⟨ha0, hb0⟩ := h₀
  set x := Real.sqrt a with hx_def
  set y := Real.sqrt b with hy_def
  have hx_pos : 0 < x := by rw [hx_def]; exact Real.sqrt_pos.2 ha0
  have hy_pos : 0 < y := by rw [hy_def]; exact Real.sqrt_pos.2 hb0
  have hx_sq : x ^ 2 = a := by rw [hx_def]; exact Real.sq_sqrt (le_of_lt ha0)
  have hy_sq : y ^ 2 = b := by rw [hy_def]; exact Real.sq_sqrt (le_of_lt hb0)
  have hy_le_hx : y ≤ x := by rw [hx_def, hy_def]; exact Real.sqrt_le_sqrt h₁
  have hsqrt_mul : Real.sqrt (a * b) = x * y := by
    rw [hx_def, hy_def, Real.sqrt_mul (le_of_lt ha0)]
  have hLHS : (a + b) / 2 - Real.sqrt (a * b) = (x - y) ^ 2 / 2 := by
    rw [hsqrt_mul, ← hx_sq, ← hy_sq]; ring
  have hRHS : (a - b) ^ 2 / (8 * b) = (x - y) ^ 2 * ((x + y) ^ 2 / (8 * y ^ 2)) := by
    rw [← hx_sq, ← hy_sq]
    have hnum : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
    rw [hnum, mul_div_assoc]
  rw [hLHS, hRHS]
  have hfactor : (1 / 2 : ℝ) ≤ (x + y) ^ 2 / (8 * y ^ 2) := by
    have hpos : (0 : ℝ) < 8 * y ^ 2 := mul_pos (by norm_num) (pow_pos hy_pos 2)
    rw [le_div_iff₀ hpos]
    have hprod : 0 ≤ (x - y) * (x + 3 * y) :=
      mul_nonneg (by linarith) (by linarith [hx_pos.le, hy_pos.le])
    nlinarith [hprod]
  have hd : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have heq : (x - y) ^ 2 / 2 = (x - y) ^ 2 * (1 / 2 : ℝ) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hfactor hd
