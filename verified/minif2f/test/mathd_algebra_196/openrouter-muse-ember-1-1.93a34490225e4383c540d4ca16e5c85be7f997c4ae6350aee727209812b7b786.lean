import Mathlib

open scoped Nat
open scoped Real

/-- Find the sum of all solutions of the equation $|2-x|= 3$. -/
theorem mathd_algebra_196 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ abs (2 - x) = 3) :
    ∑ k ∈ S, k = 4 := by
  have hS : S = {-1, 5} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h₀ x]
    constructor
    · intro h
      rcases abs_choice (2 - x) with h1 | h1
      · left
        have h2 : 2 - x = 3 := by rw [← h1]; exact h
        linarith
      · right
        have h2 : -(2 - x) = 3 := by rw [← h1]; exact h
        linarith
    · intro h
      rcases h with rfl | rfl
      · norm_num
      · norm_num
  rw [hS, Finset.sum_pair (by norm_num : (-1 : ℝ) ≠ 5)]
  norm_num
