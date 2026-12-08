import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 15. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex15 {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  obtain ⟨k, hk⟩ := h₀
  have hm_pos : 0 < m := by omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk
      simp at hk
      omega
    · exact h
  have hdiv : n / m = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k hm_pos
  refine ⟨?_, ?_⟩
  · rw [hdiv, hk]
    exact dvd_mul_left k m
  · rw [hdiv, hk]
    calc k < 2 * k := by omega
      _ ≤ m * k := by
        apply Nat.mul_le_mul_right
        exact h₁
