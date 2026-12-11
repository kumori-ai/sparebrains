import Mathlib

open scoped Nat
open scoped Real

/-- What is the sum of the two values of $x$ for which $(x+3)^2 = 121$? -/
theorem mathd_algebra_215 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ (x + 3) ^ 2 = 121) :
    ∑ k ∈ S, k = -6 := by
  have hS : S = {8, -14} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h₀ x]
    constructor
    · intro h
      have hfact : (x + 3 - 11) * (x + 3 + 11) = 0 := by
        have heq : (x + 3 - 11) * (x + 3 + 11) = (x + 3) ^ 2 - 121 := by ring
        rw [heq, h]
        norm_num
      rcases mul_eq_zero.mp hfact with h1 | h1
      · left
        linarith
      · right
        linarith
    · intro h
      rcases h with rfl | rfl <;> norm_num
  have hnot : (8 : ℝ) ∉ ({-14} : Finset ℝ) := by
    simp only [Finset.mem_singleton]
    norm_num
  rw [hS, Finset.sum_insert hnot, Finset.sum_singleton]
  norm_num
