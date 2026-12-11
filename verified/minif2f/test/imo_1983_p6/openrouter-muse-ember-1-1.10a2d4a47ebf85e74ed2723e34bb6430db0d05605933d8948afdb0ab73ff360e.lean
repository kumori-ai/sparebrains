import Mathlib

open scoped Nat
open scoped Real

/-- Let $ a$, $ b$ and $ c$ be the lengths of the sides of a triangle. Prove that
\[ a^{2}b(a -{} b) +{} b^{2}c(b -{} c) +{} c^{2}a(c -{} a)\ge 0.
\]
Determine when equality occurs. -/
theorem imo_1983_p6 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : c < a + b) (h₂ : b < a + c)
    (h₃ : a < b + c) : 0 ≤ a ^ 2 * b * (a - b) + b ^ 2 * c * (b - c) + c ^ 2 * a * (c - a) := by
  set x : ℝ := (b + c - a) / 2 with hx_def
  set y : ℝ := (c + a - b) / 2 with hy_def
  set z : ℝ := (a + b - c) / 2 with hz_def
  have hx : 0 < x := by rw [hx_def]; linarith [h₃]
  have hy : 0 < y := by rw [hy_def]; linarith [h₂]
  have hz : 0 < z := by rw [hz_def]; linarith [h₁]
  have ha : a = y + z := by rw [hy_def, hz_def]; ring
  have hb : b = z + x := by rw [hz_def, hx_def]; ring
  have hc : c = x + y := by rw [hx_def, hy_def]; ring
  have h_eq : a ^ 2 * b * (a - b) + b ^ 2 * c * (b - c) + c ^ 2 * a * (c - a)
      = 2 * (x * z * (x - y) ^ 2 + x * y * (y - z) ^ 2 + y * z * (z - x) ^ 2) := by
    rw [ha, hb, hc]; ring
  rw [h_eq]
  have t1 : 0 ≤ x * z * (x - y) ^ 2 := mul_nonneg (mul_nonneg hx.le hz.le) (sq_nonneg _)
  have t2 : 0 ≤ x * y * (y - z) ^ 2 := mul_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg _)
  have t3 : 0 ≤ y * z * (z - x) ^ 2 := mul_nonneg (mul_nonneg hy.le hz.le) (sq_nonneg _)
  linarith
