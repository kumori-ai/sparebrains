import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 15. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex15 {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  obtain ⟨k, rfl⟩ := h₀
  have hmpos : 0 < m := by omega
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp at h₂
    · exact h
  rw [Nat.mul_div_cancel_left k hmpos]
  refine ⟨dvd_mul_left k m, ?_⟩
  have hle : 2 * k ≤ m * k := mul_le_mul_of_nonneg_right h₁ (Nat.zero_le k)
  omega
