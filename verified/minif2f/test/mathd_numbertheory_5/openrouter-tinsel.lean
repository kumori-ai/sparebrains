import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest integer greater than 10 that is both a perfect square and a perfect cube? -/
theorem mathd_numbertheory_5 (n : ℕ) (h₀ : 10 ≤ n) (h₁ : ∃ x, x ^ 2 = n) (h₂ : ∃ t, t ^ 3 = n) :
    64 ≤ n := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  by_contra h
  push_neg at h
  have hx_lt : x < 8 := by
    by_contra hx8
    push_neg at hx8
    have h64 : 64 ≤ x ^ 2 := by
      calc
        64 = 8 * 8 := by norm_num
        _ ≤ x * x := Nat.mul_le_mul hx8 hx8
        _ = x ^ 2 := by ring
    omega
  have ht_lt : t < 4 := by
    by_contra ht4
    push_neg at ht4
    have h64 : 64 ≤ t ^ 3 := by
      calc
        64 = 4 * 4 * 4 := by norm_num
        _ ≤ t * t * t := Nat.mul_le_mul (Nat.mul_le_mul ht4 ht4) ht4
        _ = t ^ 3 := by ring
    omega
  interval_cases t <;> interval_cases x <;> norm_num at hx ht h₀ <;> omega
