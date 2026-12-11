import Mathlib

open scoped Nat
open scoped Real

/--
If $\left(\sqrt[4]{11}\right)^{3x-3}=\frac{1}{5}$, what is the value of $\left(\sqrt[4]{11}\right)^{6x+2}$? Express your answer as a fraction. -/
theorem mathd_algebra_275 (x : ℝ) (h : ((11 : ℝ) ^ (1 / 4 : ℝ)) ^ (3 * x - 3) = 1 / 5) :
    ((11 : ℝ) ^ (1 / 4 : ℝ)) ^ (6 * x + 2) = 121 / 25 := by
  have ha_pos : 0 < (11 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have ha_nonneg : 0 ≤ (11 : ℝ) ^ (1 / 4 : ℝ) := ha_pos.le
  have ha8 : ((11 : ℝ) ^ (1 / 4 : ℝ)) ^ (8 : ℝ) = 121 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 11)]
    have e1 : (1 / 4 : ℝ) * 8 = 2 := by norm_num
    rw [e1]
    have e2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e2, Real.rpow_natCast]
    norm_num
  have hsplit : (6 * x + 2) = (3 * x - 3) * 2 + 8 := by ring
  rw [hsplit, Real.rpow_add ha_pos, Real.rpow_mul ha_nonneg, h, ha8]
  have e2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e2, Real.rpow_natCast]
  norm_num
