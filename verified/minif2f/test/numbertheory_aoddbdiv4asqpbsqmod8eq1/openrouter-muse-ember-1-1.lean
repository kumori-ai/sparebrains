import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_aoddbdiv4asqpbsqmod8eq1 (a : ℤ) (b : ℕ) (h₀ : Odd a) (h₁ : 4 ∣ b) :
    (a ^ 2 + b ^ 2) % 8 = 1 := by
  obtain ⟨k, hk⟩ := h₀
  obtain ⟨c, hc⟩ := h₁
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h_eq : a ^ 2 + (b : ℤ) ^ 2 = 8 * (2 * m ^ 2 + m + 2 * (c : ℤ) ^ 2) + 1 := by
      rw [hk, hm, hc]
      push_cast
      ring
    rw [h_eq]
    omega
  · have h_eq : a ^ 2 + (b : ℤ) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 2 * (c : ℤ) ^ 2 + 1) + 1 := by
      rw [hk, hm, hc]
      push_cast
      ring
    rw [h_eq]
    omega
