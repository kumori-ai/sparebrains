import Mathlib

open Set

/-- Mathematics in Lean, Chapter 4 §1 (Sets), exercise 8. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c04_s01_ex08 : { n | Nat.Prime n } ∩ { n | n > 2 } ⊆ { n | ¬Even n } := by
  intro n hn
  obtain ⟨hp, hgt⟩ := hn
  have hgt' : n > 2 := hgt
  intro heven
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp heven
  rcases Nat.Prime.eq_one_or_self_of_dvd hp 2 hdvd with h | h
  · omega
  · omega
