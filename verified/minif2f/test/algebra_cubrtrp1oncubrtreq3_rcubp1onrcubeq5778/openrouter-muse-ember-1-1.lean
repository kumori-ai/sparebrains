import Mathlib

open scoped Nat
open scoped Real

theorem algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 (r : ℝ)
    (h₀ : r ^ ((1 : ℝ) / 3) + 1 / r ^ ((1 : ℝ) / 3) = 3)
    (h₁ : 0 < r) : r ^ 3 + 1 / r ^ 3 = 5778 := by
  have key : ∀ t : ℝ, t ≠ 0 → t + t⁻¹ = 3 → t ^ 9 + (t⁻¹) ^ 9 = 5778 := by
    intro t ht_ne ht_sum
    have h_inv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
    have h_a : t ^ 2 * t⁻¹ = t := by
      calc t ^ 2 * t⁻¹ = t * (t * t⁻¹) := by ring
        _ = t := by rw [h_inv, mul_one]
    have h_b : t * (t⁻¹) ^ 2 = t⁻¹ := by
      calc t * (t⁻¹) ^ 2 = (t * t⁻¹) * t⁻¹ := by ring
        _ = t⁻¹ := by rw [h_inv, one_mul]
    have hexp : (t + t⁻¹) ^ 3
        = t ^ 3 + (t⁻¹) ^ 3 + 3 * (t ^ 2 * t⁻¹) + 3 * (t * (t⁻¹) ^ 2) := by ring
    rw [h_a, h_b] at hexp
    have h3 : t ^ 3 + (t⁻¹) ^ 3 = 18 := by
      rw [ht_sum] at hexp
      linarith
    have hprod : t ^ 3 * (t⁻¹) ^ 3 = 1 := by
      rw [← mul_pow, h_inv, one_pow]
    have hid2 : (t ^ 3) ^ 3 + ((t⁻¹) ^ 3) ^ 3
        = (t ^ 3 + (t⁻¹) ^ 3) ^ 3
          - 3 * (t ^ 3 * (t⁻¹) ^ 3) * (t ^ 3 + (t⁻¹) ^ 3) := by ring
    have e1 : t ^ 9 = (t ^ 3) ^ 3 := by ring
    have e2 : (t⁻¹) ^ 9 = ((t⁻¹) ^ 3) ^ 3 := by ring
    rw [e1, e2, hid2, h3, hprod]
    norm_num
  have ht_pos : 0 < r ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h₁ _
  have ht_ne : r ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt ht_pos
  have ht_sum : r ^ ((1 : ℝ) / 3) + (r ^ ((1 : ℝ) / 3))⁻¹ = 3 := by
    rw [← one_div]
    exact h₀
  have h9 := key _ ht_ne ht_sum
  have ht3 : (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h₁.le]
    rw [show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have e1 : (r ^ ((1 : ℝ) / 3)) ^ 9 = r ^ 3 := by
    calc (r ^ ((1 : ℝ) / 3)) ^ 9 = ((r ^ ((1 : ℝ) / 3)) ^ 3) ^ 3 := by ring
      _ = r ^ 3 := by rw [ht3]
  have e2 : ((r ^ ((1 : ℝ) / 3))⁻¹) ^ 9 = 1 / r ^ 3 := by
    rw [inv_pow, e1, one_div]
  rw [e1, e2] at h9
  exact h9
