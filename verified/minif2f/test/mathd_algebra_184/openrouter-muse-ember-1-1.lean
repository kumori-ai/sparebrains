import Mathlib

open scoped Nat
open scoped Real

/--
We have two geometric sequences of positive real numbers: $$6,a,b\text{ and }\frac{1}{b},a,54$$Solve for $a$. -/
theorem mathd_algebra_184 (a b : NNReal) (h₀ : 0 < a ∧ 0 < b) (h₁ : a ^ 2 = 6 * b)
    (h₂ : a ^ 2 = 54 / b) : a = 3 * NNReal.sqrt 2 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h₀.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast h₀.2
  have h1' : (a : ℝ) ^ 2 = 6 * (b : ℝ) := by exact_mod_cast h₁
  have h2' : (a : ℝ) ^ 2 = 54 / (b : ℝ) := by exact_mod_cast h₂
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hb_eq : (b : ℝ) = 3 := by
    have h_eq : 6 * (b : ℝ) = 54 / (b : ℝ) := by rw [← h1', h2']
    have hB2 : (b : ℝ) ^ 2 = 9 := by
      field_simp [hb_ne] at h_eq
      nlinarith [h_eq]
    have hfact : ((b : ℝ) - 3) * ((b : ℝ) + 3) = 0 := by
      have hid : ((b : ℝ) - 3) * ((b : ℝ) + 3) = (b : ℝ) ^ 2 - 9 := by ring
      rw [hid, hB2]
      norm_num
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith
  have ha2 : (a : ℝ) ^ 2 = 18 := by
    rw [h1', hb_eq]
    norm_num
  have hgoal_real : (a : ℝ) = 3 * Real.sqrt 2 := by
    have hs_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrhs_sq : (3 * Real.sqrt 2) ^ 2 = 18 := by
      rw [mul_pow, hs_sq]
      norm_num
    have hfact : ((a : ℝ) - 3 * Real.sqrt 2) * ((a : ℝ) + 3 * Real.sqrt 2) = 0 := by
      have hid : ((a : ℝ) - 3 * Real.sqrt 2) * ((a : ℝ) + 3 * Real.sqrt 2)
          = (a : ℝ) ^ 2 - (3 * Real.sqrt 2) ^ 2 := by ring
      rw [hid, ha2, hrhs_sq]
      norm_num
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · linarith [ha_pos, hs_nonneg]
  rw [← NNReal.coe_inj]
  simpa using hgoal_real
