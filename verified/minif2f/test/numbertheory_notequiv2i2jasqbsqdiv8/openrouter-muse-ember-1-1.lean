import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_notequiv2i2jasqbsqdiv8 :
    ¬∀ a b : ℤ, (∃ i j, a = 2 * i ∧ b = 2 * j) ↔ ∃ k, a ^ 2 + b ^ 2 = 8 * k := by
  intro h
  obtain ⟨k, hk⟩ := (h 2 0).mp ⟨1, 0, by norm_num, by norm_num⟩
  have h4 : (4 : ℤ) = 8 * k := by
    calc (4 : ℤ) = 2 ^ 2 + 0 ^ 2 := by norm_num
    _ = 8 * k := hk
  omega
