import Mathlib

open scoped Nat
open scoped Real

/-- Find the sum of all solutions of the equation $|2-x|= 3$. -/
theorem mathd_algebra_196 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ abs (2 - x) = 3) :
    ∑ k ∈ S, k = 4 := by
  have hS : S = {-1, 5} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h₀ x, abs_eq (show (0 : ℝ) ≤ 3 by norm_num)]
    constructor
    · intro h
      rcases h with h | h
      · left
        linarith
      · right
        linarith
    · intro h
      rcases h with h | h
      · left
        rw [h]
        norm_num
      · right
        rw [h]
        norm_num
  rw [hS]
  have hne : (-1 : ℝ) ≠ 5 := by norm_num
  rw [Finset.sum_pair hne]
  norm_num
