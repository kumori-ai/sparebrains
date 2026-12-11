import Mathlib

open scoped Nat
open scoped Real

theorem algebra_apbpceq2_abpbcpcaeq1_aleq1on3anbleq1ancleq4on3 (a b c : ℝ) (h₀ : a ≤ b ∧ b ≤ c)
    (h₁ : a + b + c = 2) (h₂ : a * b + b * c + c * a = 1) :
    0 ≤ a ∧ a ≤ 1 / 3 ∧ 1 / 3 ≤ b ∧ b ≤ 1 ∧ 1 ≤ c ∧ c ≤ 4 / 3 := by
  set x := b - a with hx_def
  set y := c - b with hy_def
  have hx : 0 ≤ x := sub_nonneg.mpr h₀.1
  have hy : 0 ≤ y := sub_nonneg.mpr h₀.2
  have hxy : x ^ 2 + x * y + y ^ 2 = 1 := by
    rw [hx_def, hy_def]
    have h : (b - a) ^ 2 + (b - a) * (c - b) + (c - b) ^ 2
        = (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) := by ring
    rw [h, h₁, h₂]
    norm_num
  have ha3 : 3 * a = 2 - 2 * x - y := by linarith [h₁, hx_def, hy_def]
  have hb3 : 3 * b = 2 + x - y := by linarith [h₁, hx_def, hy_def]
  have hc3 : 3 * c = 2 + x + 2 * y := by linarith [h₁, hx_def, hy_def]
  have ht1 : 0 ≤ 2 * x + y := by linarith
  have ht2 : 0 ≤ x + 2 * y := by linarith
  have hxy_prod : 0 ≤ x * y := mul_nonneg hx hy
  have ht1_ge : 1 ≤ 2 * x + y := by
    nlinarith [hxy_prod, sq_nonneg x, sq_nonneg y, sq_nonneg (2 * x + y - 1)]
  have ht1_le : 2 * x + y ≤ 2 := by
    nlinarith [sq_nonneg y, sq_nonneg (2 * x + y - 2)]
  have ht2_ge : 1 ≤ x + 2 * y := by
    nlinarith [hxy_prod, sq_nonneg x, sq_nonneg y, sq_nonneg (x + 2 * y - 1)]
  have ht2_le : x + 2 * y ≤ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg (x + 2 * y - 2)]
  have hd_ge : -1 ≤ x - y := by
    nlinarith [hxy_prod, sq_nonneg (x - y + 1), sq_nonneg (x - y)]
  have hd_le : x - y ≤ 1 := by
    nlinarith [hxy_prod, sq_nonneg (x - y - 1), sq_nonneg (x - y)]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
