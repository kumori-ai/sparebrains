import Mathlib

open scoped Nat
open scoped Real

theorem algebra_9onxpypzleqsum2onxpy (x y z : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) :
    9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x) := by
  obtain ⟨hx, hy, hz⟩ := h₀
  have hxy : 0 < x + y := add_pos hx hy
  have hyz : 0 < y + z := add_pos hy hz
  have hzx : 0 < z + x := add_pos hz hx
  have hs : 0 < x + y + z := add_pos hxy hz
  have hxy' : (x + y) ≠ 0 := ne_of_gt hxy
  have hyz' : (y + z) ≠ 0 := ne_of_gt hyz
  have hzx' : (z + x) ≠ 0 := ne_of_gt hzx
  have hs' : (x + y + z) ≠ 0 := ne_of_gt hs
  have hnum : 0 ≤ (y + z) * ((z + x) - (x + y)) ^ 2 +
      (z + x) * ((x + y) - (y + z)) ^ 2 +
      (x + y) * ((y + z) - (z + x)) ^ 2 := by
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg hyz.le (sq_nonneg _)
      · exact mul_nonneg hzx.le (sq_nonneg _)
    · exact mul_nonneg hxy.le (sq_nonneg _)
  have hid : ((y + z) + (z + x) + (x + y)) *
        (1 / (y + z) + 1 / (z + x) + 1 / (x + y)) - 9 =
      ((y + z) * ((z + x) - (x + y)) ^ 2 +
        (z + x) * ((x + y) - (y + z)) ^ 2 +
        (x + y) * ((y + z) - (z + x)) ^ 2) /
        ((y + z) * (z + x) * (x + y)) := by
    field_simp
    ring
  have hge : 9 ≤ ((y + z) + (z + x) + (x + y)) *
      (1 / (y + z) + 1 / (z + x) + 1 / (x + y)) := by
    have hnonneg : 0 ≤ ((y + z) * ((z + x) - (x + y)) ^ 2 +
        (z + x) * ((x + y) - (y + z)) ^ 2 +
        (x + y) * ((y + z) - (z + x)) ^ 2) /
        ((y + z) * (z + x) * (x + y)) :=
      div_nonneg hnum (mul_pos (mul_pos hyz hzx) hxy).le
    linarith
  rw [div_le_iff₀ hs]
  have heq : (2 / (x + y) + 2 / (y + z) + 2 / (z + x)) * (x + y + z) =
      ((y + z) + (z + x) + (x + y)) *
        (1 / (y + z) + 1 / (z + x) + 1 / (x + y)) := by
    ring
  rw [heq]
  exact hge
