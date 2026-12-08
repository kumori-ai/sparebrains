import Mathlib

open scoped Nat
open scoped Real

/--
If $a$ and $b$ are real numbers, $a^2b^3=\frac{32}{27}$, and $\frac{a}{b^3}=\frac{27}{4}$, what is $a+b$? -/
theorem mathd_algebra_362 (a b : ℝ) (h₀ : a ^ 2 * b ^ 3 = 32 / 27) (h₁ : a / b ^ 3 = 27 / 4) :
    a + b = 8 / 3 := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0] at h₀
    norm_num at h₀
  have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
  have ha_eq : a = 27 / 4 * b ^ 3 := (div_eq_iff hb3).mp h₁
  have ha3 : a ^ 3 = 8 := by
    have h : a ^ 3 = (27 / 4) * (a ^ 2 * b ^ 3) := by
      rw [ha_eq]
      ring
    rw [h, h₀]
    norm_num
  have ha2 : a = 2 := by
    have hfact : (a - 2) * (a ^ 2 + 2 * a + 4) = 0 := by
      have h_expand : (a - 2) * (a ^ 2 + 2 * a + 4) = a ^ 3 - 8 := by ring
      rw [h_expand, ha3]
      norm_num
    have hpos : 0 < a ^ 2 + 2 * a + 4 := by
      have h_expand : a ^ 2 + 2 * a + 4 = (a + 1) ^ 2 + 3 := by ring
      rw [h_expand]
      nlinarith [sq_nonneg (a + 1)]
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith
  have hb3val : b ^ 3 = 8 / 27 := by
    rw [ha2] at h₀
    linear_combination (1 / 4) * h₀
  have hb2 : b = 2 / 3 := by
    have hfact : (b - 2 / 3) * (b ^ 2 + (2 / 3) * b + 4 / 9) = 0 := by
      have h_expand : (b - 2 / 3) * (b ^ 2 + (2 / 3) * b + 4 / 9) = b ^ 3 - 8 / 27 := by ring
      rw [h_expand, hb3val]
      norm_num
    have hpos : 0 < b ^ 2 + (2 / 3) * b + 4 / 9 := by
      have h_expand : b ^ 2 + (2 / 3) * b + 4 / 9 = (b + 1 / 3) ^ 2 + 1 / 3 := by ring
      rw [h_expand]
      nlinarith [sq_nonneg (b + 1 / 3)]
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith
  rw [ha2, hb2]
  norm_num
