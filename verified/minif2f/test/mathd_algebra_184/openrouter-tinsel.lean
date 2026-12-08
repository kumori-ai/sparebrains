import Mathlib

open scoped Nat
open scoped Real

/--
We have two geometric sequences of positive real numbers: $$6,a,b\text{ and }\frac{1}{b},a,54$$Solve for $a$. -/
theorem mathd_algebra_184 (a b : NNReal) (h₀ : 0 < a ∧ 0 < b) (h₁ : a ^ 2 = 6 * b)
    (h₂ : a ^ 2 = 54 / b) : a = 3 * NNReal.sqrt 2 := by
  obtain ⟨ha_pos, hb_pos⟩ := h₀
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have h1R : (a : ℝ) ^ 2 = 6 * (b : ℝ) := by exact_mod_cast h₁
  have h2R : (a : ℝ) ^ 2 = 54 / (b : ℝ) := by exact_mod_cast h₂
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_posR
  have h_eq : 6 * (b : ℝ) = 54 / (b : ℝ) := h1R.symm.trans h2R
  have hb2 : (b : ℝ) ^ 2 = 9 := by
    field_simp [hb_ne] at h_eq
    ring_nf at h_eq ⊢
    linarith
  have hbR : (b : ℝ) = 3 := by
    have h : (b : ℝ) = Real.sqrt 9 := by
      rw [← hb2]
      exact (Real.sqrt_sq hb_posR.le).symm
    rw [h]
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)]
  have ha2 : (a : ℝ) ^ 2 = 18 := by
    rw [h1R, hbR]
    norm_num
  have haR : (a : ℝ) = 3 * Real.sqrt 2 := by
    have hsqrt : (a : ℝ) = Real.sqrt 18 := by
      rw [← ha2]
      exact (Real.sqrt_sq ha_posR.le).symm
    rw [hsqrt]
    have h18 : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
    rw [h18, Real.sqrt_mul (show (0 : ℝ) ≤ 3 ^ 2 by norm_num), Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)]
  apply NNReal.coe_injective
  simp [haR]
