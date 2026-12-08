import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_aoddbdiv4asqpbsqmod8eq1 (a : ℤ) (b : ℕ) (h₀ : Odd a) (h₁ : 4 ∣ b) :
    (a ^ 2 + b ^ 2) % 8 = 1 := by
  obtain ⟨k, hk⟩ := h₀
  obtain ⟨m, hm⟩ := h₁
  subst hk
  subst hm
  push_cast
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have h_eq : (2 * (t + t) + 1) ^ 2 + (4 * (m : ℤ)) ^ 2
        = 1 + 8 * (2 * t ^ 2 + t + 2 * (m : ℤ) ^ 2) := by ring
    try rw [h_eq]
    omega
  · subst ht
    have h_eq : (2 * (2 * t + 1) + 1) ^ 2 + (4 * (m : ℤ)) ^ 2
        = 1 + 8 * (2 * t ^ 2 + 3 * t + 1 + 2 * (m : ℤ) ^ 2) := by ring
    try rw [h_eq]
    omega
