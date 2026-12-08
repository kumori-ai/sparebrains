import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 15. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex15 {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  obtain ⟨k, hk⟩ := h₀
  have hmpos : 0 < m := by omega
  have hdiv : n / m = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k hmpos
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [hk, h, mul_zero] at h₂
      omega
    · exact h
  constructor
  · rw [hdiv, hk]
    exact ⟨m, mul_comm m k⟩
  · rw [hdiv, hk]
    have hlt : 1 * k < m * k := mul_lt_mul_of_pos_right (by omega) hkpos
    simpa using hlt
