import Mathlib

open scoped Nat
open scoped Real

theorem algebra_apbpceq2_abpbcpcaeq1_aleq1on3anbleq1ancleq4on3 (a b c : ℝ) (h₀ : a ≤ b ∧ b ≤ c)
    (h₁ : a + b + c = 2) (h₂ : a * b + b * c + c * a = 1) :
    0 ≤ a ∧ a ≤ 1 / 3 ∧ 1 / 3 ≤ b ∧ b ≤ 1 ∧ 1 ≤ c ∧ c ≤ 4 / 3 := by
  have key : ∀ x y z : ℝ, x ≤ y → y ≤ z → x + y + z = 1 →
      x * y + y * z + z * x = 0 → x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      -1 / 3 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 2 / 3 ∧ 2 / 3 ≤ z ∧ z ≤ 1 := by
    intro x y z hxy hyz hsum hprod hsq
    have hx_le0 : x ≤ 0 := by
      by_contra h
      push_neg at h
      have hy_pos : 0 < y := lt_of_lt_of_le h hxy
      have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
      have p1 : 0 < x * y := mul_pos h hy_pos
      have p2 : 0 < y * z := mul_pos hy_pos hz_pos
      have p3 : 0 < z * x := mul_pos hz_pos h
      linarith [hprod, p1, p2, p3]
    have hy_ge0 : 0 ≤ y := by
      by_contra hy
      push_neg at hy
      have hx_neg : x < 0 := lt_of_le_of_lt hxy hy
      have hz_pos : 0 < z := by linarith [hsum, hx_neg, hy]
      have hp : 0 < -x := by linarith
      have hq : 0 < -y := by linarith
      have hpq_pos : 0 < (-x) * (-y) := mul_pos hp hq
      have heq : (-x) * (-y) = z * ((-x) + (-y)) := by
        linear_combination hprod
      have hlt : ((-x) + (-y)) * ((-x) + (-y)) < z * ((-x) + (-y)) := by
        apply mul_lt_mul_of_pos_right _ (by linarith : (0 : ℝ) < (-x) + (-y))
        linarith [hsum]
      have hge : 4 * ((-x) * (-y)) ≤ ((-x) + (-y)) * ((-x) + (-y)) := by
        nlinarith [sq_nonneg ((-x) - (-y))]
      nlinarith [heq, hlt, hge, hpq_pos]
    have hz_ge : 2 / 3 ≤ z := by
      by_contra h
      push_neg at h
      have hx_gt : -1 / 3 < x := by linarith [hsum, hyz, h]
      have hx2 : x ^ 2 < 1 / 9 := by
        nlinarith [mul_pos (show (0 : ℝ) < 1 / 3 - x by linarith)
          (show (0 : ℝ) < 1 / 3 + x by linarith)]
      have hz2 : z ^ 2 < 4 / 9 := by
        nlinarith [mul_pos (show (0 : ℝ) < 2 / 3 - z by linarith)
          (show (0 : ℝ) < 2 / 3 + z by linarith)]
      have hy2 : y ^ 2 ≤ z ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ z - y by linarith)
          (show (0 : ℝ) ≤ z + y by linarith)]
      nlinarith [hsq, hx2, hz2, hy2]
    have hy_le : y ≤ 2 / 3 := by
      by_contra h
      push_neg at h
      have hx_lt : x < -1 / 3 := by linarith [hsum, hyz, h]
      have hx2 : (1 / 9 : ℝ) < x ^ 2 := by
        nlinarith [mul_pos (show (0 : ℝ) < -x - 1 / 3 by linarith)
          (show (0 : ℝ) < -x + 1 / 3 by linarith)]
      have hy2 : (4 / 9 : ℝ) < y ^ 2 := by
        nlinarith [mul_pos (show (0 : ℝ) < y - 2 / 3 by linarith)
          (show (0 : ℝ) < y + 2 / 3 by linarith)]
      have hz2 : y ^ 2 ≤ z ^ 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ z - y by linarith)
          (show (0 : ℝ) ≤ z + y by linarith)]
      nlinarith [hsq, hx2, hy2, hz2]
    have hx_ge : -1 / 3 ≤ x := by
      by_contra h
      push_neg at h
      have hx2 : (1 / 9 : ℝ) < x ^ 2 := by
        nlinarith [mul_pos (show (0 : ℝ) < -x - 1 / 3 by linarith)
          (show (0 : ℝ) < -x + 1 / 3 by linarith)]
      have hsum_yz : (4 / 3 : ℝ) < y + z := by linarith [hsum, h]
      have hyz2 : (16 / 9 : ℝ) < (y + z) ^ 2 := by
        nlinarith [mul_pos (show (0 : ℝ) < y + z - 4 / 3 by linarith)
          (show (0 : ℝ) < y + z + 4 / 3 by linarith)]
      have hge : (y + z) ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by
        nlinarith [sq_nonneg (y - z)]
      nlinarith [hsq, hx2, hyz2, hge]
    have hz_le : z ≤ 1 := by
      by_contra h
      push_neg at h
      have hz2 : (1 : ℝ) < z ^ 2 := by
        nlinarith [mul_pos (show (0 : ℝ) < z - 1 by linarith)
          (show (0 : ℝ) < z + 1 by linarith)]
      nlinarith [hsq, hz2, sq_nonneg x, sq_nonneg y]
    exact ⟨hx_ge, hx_le0, hy_ge0, hy_le, hz_ge, hz_le⟩
  have hsum : (a - 1 / 3) + (b - 1 / 3) + (c - 1 / 3) = 1 := by
    linarith [h₁]
  have hprod : (a - 1 / 3) * (b - 1 / 3) + (b - 1 / 3) * (c - 1 / 3) +
      (c - 1 / 3) * (a - 1 / 3) = 0 := by
    linear_combination h₂ - (2 / 3 : ℝ) * h₁
  have hsq : (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (c - 1 / 3) ^ 2 = 1 := by
    linear_combination (a + b + c + 4 / 3) * h₁ - 2 * h₂
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
    key (a - 1 / 3) (b - 1 / 3) (c - 1 / 3) (by linarith [h₀.1]) (by linarith [h₀.2])
      hsum hprod hsq
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
