import Mathlib

open scoped Nat
open scoped Real

/-- Find the sum of all solutions of the equation $|2-x|= 3$. -/
theorem mathd_algebra_196 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ abs (2 - x) = 3) :
    ∑ k ∈ S, k = 4 := by
  have hS : S = {-1, 5} := by
    ext x
    rw [h₀]
    constructor
    · intro h
      have h1 : 2 - x = 3 ∨ 2 - x = -3 := by
        have h2 : abs (2 - x) = abs (3 : ℝ) := by rw [h]; norm_num
        rw [abs_eq_abs] at h2
        tauto
      rcases h1 with (h1 | h1)
      · have hx : x = -1 := by linarith
        subst hx
        simp
      · have hx : x = 5 := by linarith
        subst hx
        simp
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (rfl | rfl)
      · norm_num
      · norm_num
  rw [hS]
  norm_num
