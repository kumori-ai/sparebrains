import Mathlib

open scoped Nat
open scoped Real

/-- What is the sum of the two values of $x$ for which $(x+3)^2 = 121$? -/
theorem mathd_algebra_215 (S : Finset ℝ) (h₀ : ∀ x : ℝ, x ∈ S ↔ (x + 3) ^ 2 = 121) :
    ∑ k ∈ S, k = -6 := by
  have h1 : (8 : ℝ) ∈ S := by
    rw [h₀]
    norm_num
  have h2 : (-14 : ℝ) ∈ S := by
    rw [h₀]
    norm_num
  have h3 : ∀ x : ℝ, x ∈ S → x = 8 ∨ x = -14 := by
    intro x hx
    rw [h₀] at hx
    have h4 : (x + 3) ^ 2 = 121 := hx
    have h5 : (x + 3 - 11) * (x + 3 + 11) = 0 := by
      have h6 : (x + 3 - 11) * (x + 3 + 11) = (x + 3) ^ 2 - 121 := by ring
      rw [h6, h4]
      norm_num
    have h7 : x + 3 - 11 = 0 ∨ x + 3 + 11 = 0 := by
      exact (mul_eq_zero.mp h5)
    cases h7 with
    | inl h7 =>
      left
      linarith
    | inr h7 =>
      right
      linarith
  have h4 : S = {8, -14} := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have h5 : x = 8 ∨ x = -14 := h3 x hx
      cases h5 with
      | inl h5 =>
        rw [h5]
        simp
      | inr h5 =>
        rw [h5]
        simp
    · intro hx
      simp at hx
      cases hx with
      | inl hx =>
        rw [hx]
        exact h1
      | inr hx =>
        rw [hx]
        exact h2
  rw [h4]
  norm_num
