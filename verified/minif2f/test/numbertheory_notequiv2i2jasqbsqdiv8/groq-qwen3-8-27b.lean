import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_notequiv2i2jasqbsqdiv8 :
    ¬∀ a b : ℤ, (∃ i j, a = 2 * i ∧ b = 2 * j) ↔ ∃ k, a ^ 2 + b ^ 2 = 8 * k := by
  intro h
  have h1 : (∃ i j, (2 : ℤ) = 2 * i ∧ (0 : ℤ) = 2 * j) := by
    use 1, 0
    norm_num
  have h2 : ¬(∃ k : ℤ, (2 : ℤ) ^ 2 + (0 : ℤ) ^ 2 = 8 * k) := by
    intro h3
    obtain ⟨k, hk⟩ := h3
    norm_num at hk
    omega
  have h3 : (∃ k : ℤ, (2 : ℤ) ^ 2 + (0 : ℤ) ^ 2 = 8 * k) := (h 2 0).1 h1
  exact h2 h3
