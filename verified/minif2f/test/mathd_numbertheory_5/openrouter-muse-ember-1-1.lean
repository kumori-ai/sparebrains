import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest integer greater than 10 that is both a perfect square and a perfect cube? -/
theorem mathd_numbertheory_5 (n : ℕ) (h₀ : 10 ≤ n) (h₁ : ∃ x, x ^ 2 = n) (h₂ : ∃ t, t ^ 3 = n) :
    64 ≤ n := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have ht_ge : 3 ≤ t := by
    by_contra h
    push_neg at h
    interval_cases t <;> norm_num at ht <;> omega
  have ht_ne : t ≠ 3 := by
    intro h
    subst h
    have hn : n = 27 := by
      have h27 : (3 : ℕ) ^ 3 = 27 := by norm_num
      rw [h27] at ht
      exact ht.symm
    have hx27 : x ^ 2 = 27 := by rw [hx, hn]
    have hx_le : x ≤ 5 := by
      by_contra hc
      push_neg at hc
      have hle : (6 : ℕ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega : 6 ≤ x) 2
      norm_num at hle
      omega
    interval_cases x <;> norm_num at hx27
  have ht_ge4 : 4 ≤ t := by omega
  have hle : (4 : ℕ) ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht_ge4 3
  norm_num at hle
  omega
