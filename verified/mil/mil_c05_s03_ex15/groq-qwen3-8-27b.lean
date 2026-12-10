import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 15. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex15 {m n : ℕ} (h₀ : m ∣ n) (h₁ : 2 ≤ m) (h₂ : m < n) : n / m ∣ n ∧ n / m < n := by
  have h₃ : n / m ∣ n := by
    use m
    rw [Nat.mul_comm]
    exact (Nat.mul_div_cancel' h₀).symm
  have h₄ : n / m < n := by
    have h₅ : n = m * (n / m) := (Nat.mul_div_cancel' h₀).symm
    have h₆ : m * (n / m) ≥ 2 * (n / m) := by
      apply Nat.mul_le_mul_right (n / m)
      exact h₁
    have h₇ : 2 * (n / m) > n / m := by
      have h₈ : 0 < n / m := Nat.div_pos (by omega) (by omega)
      omega
    omega
  exact ⟨h₃, h₄⟩
