import Mathlib

open scoped Nat
open scoped Real

theorem algebra_bleqa_apbon2msqrtableqambsqon8b (a b : ℝ) (h₀ : 0 < a ∧ 0 < b) (h₁ : b ≤ a) :
    (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b) := by
  obtain ⟨ha, hb⟩ := h₀
  set x := Real.sqrt a with hx_def
  set y := Real.sqrt b with hy_def
  have hx_nonneg : 0 ≤ x := by
    rw [hx_def]
    exact Real.sqrt_nonneg a
  have hy_nonneg : 0 ≤ y := by
    rw [hy_def]
    exact Real.sqrt_nonneg b
  have hx_sq : x ^ 2 = a := by
    rw [hx_def]
    exact Real.sq_sqrt ha.le
  have hy_sq : y ^ 2 = b := by
    rw [hy_def]
    exact Real.sq_sqrt hb.le
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hy_sq
    simp at hy_sq
    linarith
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne)
  have hxy : y ≤ x := by
    rw [hx_def, hy_def]
    exact Real.sqrt_le_sqrt h₁
  have hsqrt_ab : Real.sqrt (a * b) = x * y := by
    rw [hx_def, hy_def]
    exact Real.sqrt_mul ha.le b
  have hL : (a + b) / 2 - Real.sqrt (a * b) = (x - y) ^ 2 / 2 := by
    rw [hsqrt_ab, ← hx_sq, ← hy_sq]
    ring
  have hR : (a - b) ^ 2 / (8 * b) = (x - y) ^ 2 * (x + y) ^ 2 / (8 * y ^ 2) := by
    have hnum : (x ^ 2 - y ^ 2) ^ 2 = (x - y) ^ 2 * (x + y) ^ 2 := by ring
    rw [← hx_sq, ← hy_sq, hnum]
  rw [hL, hR]
  have hden_pos : (0 : ℝ) < 8 * y ^ 2 := mul_pos (by norm_num) (pow_pos hy_pos 2)
  have hden_ne : (8 : ℝ) * y ^ 2 ≠ 0 := ne_of_gt hden_pos
  have h2 : 4 * y ^ 2 ≤ (x + y) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show (0 : ℝ) ≤ x + 3 * y by linarith)]
  have hdiff : 0 ≤ (x - y) ^ 2 * (x + y) ^ 2 / (8 * y ^ 2) - (x - y) ^ 2 / 2 := by
    have heq : (x - y) ^ 2 * (x + y) ^ 2 / (8 * y ^ 2) - (x - y) ^ 2 / 2
        = (x - y) ^ 2 * ((x + y) ^ 2 - 4 * y ^ 2) / (8 * y ^ 2) := by
      field_simp [hden_ne, hy_ne] <;> ring
    rw [heq]
    apply div_nonneg _ hden_pos.le
    apply mul_nonneg (sq_nonneg _)
    linarith
  exact sub_nonneg.mp hdiff
