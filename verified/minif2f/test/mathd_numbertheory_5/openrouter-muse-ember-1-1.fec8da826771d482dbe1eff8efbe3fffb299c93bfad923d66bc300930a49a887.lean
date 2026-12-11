import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest integer greater than 10 that is both a perfect square and a perfect cube? -/
theorem mathd_numbertheory_5 (n : ℕ) (h₀ : 10 ≤ n) (h₁ : ∃ x, x ^ 2 = n) (h₂ : ∃ t, t ^ 3 = n) :
    64 ≤ n := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  by_cases hn : 64 ≤ n
  · exact hn
  · exfalso
    push_neg at hn
    have hx8 : x < 8 := by
      by_contra h
      push_neg at h
      have h1 : 8 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h 2
      rw [hx] at h1
      norm_num at h1
      omega
    have ht4 : t < 4 := by
      by_contra h
      push_neg at h
      have h1 : 4 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left h 3
      rw [ht] at h1
      norm_num at h1
      omega
    interval_cases x <;> interval_cases t <;> norm_num at hx ht <;> omega
