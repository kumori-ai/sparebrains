import Mathlib

open scoped Nat
open scoped Real

theorem algebra_9onxpypzleqsum2onxpy (x y z : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) :
    9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) := by
  obtain ⟨hx, hy, hz⟩ := h₀
  have hxy : 0 < x + y := by linarith
  have hyz : 0 < y + z := by linarith
  have hzx : 0 < z + x := by linarith
  have hs : 0 < x + y + z := by linarith
  have hxy' : x + y ≠ 0 := ne_of_gt hxy
  have hyz' : y + z ≠ 0 := ne_of_gt hyz
  have hzx' : z + x ≠ 0 := ne_of_gt hzx
  have hs' : x + y + z ≠ 0 := ne_of_gt hs
  have hnum : 0 ≤ (x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2 := add_nonneg (add_nonneg (mul_nonneg (le_of_lt hxy) (sq_nonneg _)) (mul_nonneg (le_of_lt hyz) (sq_nonneg _))) (mul_nonneg (le_of_lt hzx) (sq_nonneg _))
  have hden : 0 < (x + y + z) * (x + y) * (y + z) * (z + x) := mul_pos (mul_pos (mul_pos hs hxy) hyz) hzx
  have hden' : (x + y + z) * (x + y) * (y + z) * (z + x) ≠ 0 := ne_of_gt hden
  have h_eq : 2 / (x + y) + 2 / (y + z) + 2 / (z + x) - 9 / (x + y + z)
      = ((x + y) * (x - y) ^ 2 + (y + z) * (y - z) ^ 2 + (z + x) * (z - x) ^ 2)
        / ((x + y + z) * (x + y) * (y + z) * (z + x)) := by
    field_simp [hxy', hyz', hzx', hs', hden'] <;> ring
  have hdiff : 0 ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) - 9 / (x + y + z) := by
    rw [h_eq]
    exact div_nonneg hnum (le_of_lt hden)
  linarith
