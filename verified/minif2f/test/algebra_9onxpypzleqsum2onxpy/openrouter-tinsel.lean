import Mathlib

open scoped Nat
open scoped Real

theorem algebra_9onxpypzleqsum2onxpy (x y z : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) :
    9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) := by
  obtain ⟨hx, hy, hz⟩ := h₀
  have hxy : 0 < x + y := by linarith
  have hyz : 0 < y + z := by linarith
  have hzx : 0 < z + x := by linarith
  have hsum : 0 < x + y + z := by linarith
  have hN : 0 ≤ (x - y) ^ 2 * (x + y) + (y - z) ^ 2 * (y + z) + (z - x) ^ 2 * (z + x) := by
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (by positivity) (le_of_lt hxy)
      · exact mul_nonneg (by positivity) (le_of_lt hyz)
    · exact mul_nonneg (by positivity) (le_of_lt hzx)
  have hden_pos : 0 < (x + y) * (y + z) * (z + x) * (x + y + z) :=
    mul_pos (mul_pos (mul_pos hxy hyz) hzx) hsum
  have hid : 2 / (x + y) + 2 / (y + z) + 2 / (z + x) - 9 / (x + y + z)
      = ((x - y) ^ 2 * (x + y) + (y - z) ^ 2 * (y + z) + (z - x) ^ 2 * (z + x))
        / ((x + y) * (y + z) * (z + x) * (x + y + z)) := by
    field_simp [ne_of_gt hxy, ne_of_gt hyz, ne_of_gt hzx, ne_of_gt hsum, ne_of_gt hden_pos]
    ring
  have hge : 0 ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) - 9 / (x + y + z) := by
    rw [hid]
    exact div_nonneg hN (le_of_lt hden_pos)
  linarith
