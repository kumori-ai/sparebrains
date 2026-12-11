import Mathlib

/-- Mathematics in Lean, Chapter 5 §1 (Irrational Roots), exercise 1. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s01_ex01 {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨k, hk⟩ := hm
    exact ⟨k, by omega⟩
  · obtain ⟨k, hk⟩ := hm
    obtain ⟨t, ht⟩ := h
    rw [hk] at ht
    have hexp : (2 * k + 1) ^ 2 = 2 * (2 * k * k + 2 * k) + 1 := by ring
    rw [hexp] at ht
    omega
