import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer, other than $1$, that is both a perfect cube and a perfect fourth power? -/
theorem mathd_numbertheory_296 : IsLeast {n : ℕ | 2 ≤ n ∧ ∃ x, x ^ 3 = n ∧ ∃ t, t ^ 4 = n} 4096 := by
  refine ⟨?_, ?_⟩
  · show 2 ≤ 4096 ∧ ∃ x, x ^ 3 = 4096 ∧ ∃ t, t ^ 4 = 4096
    refine ⟨?_, 16, ?_, 8, ?_⟩ <;> norm_num
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn
    obtain ⟨hn2, x, hx, t, ht⟩ := hn
    by_contra h
    push_neg at h
    have hx_ge : 2 ≤ x := by
      by_contra hxc
      push_neg at hxc
      have hle : x ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left (show x ≤ 1 by omega) 3
      rw [hx] at hle
      norm_num at hle
      omega
    have ht_ge : 2 ≤ t := by
      by_contra htc
      push_neg at htc
      have hle : t ^ 4 ≤ 1 ^ 4 := Nat.pow_le_pow_left (show t ≤ 1 by omega) 4
      rw [ht] at hle
      norm_num at hle
      omega
    have hx_lt : x < 16 := by
      by_contra hxc
      push_neg at hxc
      have hle : 16 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hxc 3
      rw [hx] at hle
      norm_num at hle
      omega
    have ht_lt : t < 8 := by
      by_contra htc
      push_neg at htc
      have hle : 8 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left htc 4
      rw [ht] at hle
      norm_num at hle
      omega
    interval_cases x <;> interval_cases t <;> norm_num at hx ht <;> omega
