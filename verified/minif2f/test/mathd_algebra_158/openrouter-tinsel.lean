import Mathlib

open scoped Nat
open scoped Real

/--
The sum of 5 consecutive even integers is 4 less than the sum of the first 8 consecutive odd counting numbers. What is the smallest of the even integers? -/
theorem mathd_algebra_158 (a : ℕ) (h₀ : Even a)
    (h₁ : ↑(∑ k ∈ Finset.range 8, (2 * k + 1)) - ↑(∑ k ∈ Finset.range 5, (a + 2 * k)) = (4 : ℤ)) :
    a = 8 := by
  have h8 : (∑ k ∈ Finset.range 8, (2 * k + 1)) = 64 := by
    norm_num [Finset.sum_range_succ]
  have h5 : (∑ k ∈ Finset.range 5, (a + 2 * k)) = 5 * a + 20 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [h8, h5] at h₁
  push_cast at h₁
  omega
