import Mathlib

open scoped Nat
open scoped Real

/-- Find the sum of all solutions of the equation $|2-x|= 3$. -/
theorem mathd_algebra_196 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ abs (2 - x) = 3) :
    ∑ k ∈ S, k = 4 := by
  have hS : S = {-1, 5} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h := (h₀ x).mp hx
      rcases abs_choice (2 - x) with habs | habs
      · rw [habs] at h
        left
        linarith
      · rw [habs] at h
        right
        linarith
    · intro hx
      apply (h₀ x).mpr
      rcases hx with rfl | rfl
      · norm_num
      · norm_num
  have hne : (-1 : ℝ) ∉ ({5} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    norm_num
  rw [hS, Finset.sum_insert hne, Finset.sum_singleton]
  norm_num
