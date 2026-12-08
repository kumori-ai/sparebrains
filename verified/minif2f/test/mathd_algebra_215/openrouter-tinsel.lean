import Mathlib

open scoped Nat
open scoped Real

/-- What is the sum of the two values of $x$ for which $(x+3)^2 = 121$? -/
theorem mathd_algebra_215 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ (x + 3) ^ 2 = 121) :
    ∑ k ∈ S, k = -6 := by
  have hS : S = {8, -14} := by
    ext x
    rw [h₀ x]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hfact : (x - 8) * (x + 14) = 0 := by
        have h_expand : (x - 8) * (x + 14) = (x + 3) ^ 2 - 121 := by ring
        rw [h_expand, h]
        norm_num
      rcases mul_eq_zero.mp hfact with h1 | h2
      · left
        linarith
      · right
        linarith
    · intro h
      rcases h with h | h
      · rw [h]
        norm_num
      · rw [h]
        norm_num
  rw [hS, Finset.sum_pair (by norm_num : (8 : ℝ) ≠ -14)]
  norm_num
