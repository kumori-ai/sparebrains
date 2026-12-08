import Mathlib

open scoped Nat
open scoped Real

/--
A positive integer $X$ is 2 more than a multiple of 3. Its units digit is the same as the units digit of a number that is 4 more than a multiple of 5. What is the smallest possible value of $X$? -/
theorem mathd_numbertheory_559 :
    IsLeast {x : ℕ | 0 < x ∧ x % 3 = 2 ∧ ∃ y, y % 5 = 4 ∧ x % 10 = y % 10} 14 := by
  constructor
  · exact ⟨by norm_num, by norm_num, 14, by norm_num, by norm_num⟩
  · intro x hx
    obtain ⟨hxpos, hx3, y, hy5, hxy⟩ := hx
    have hy10 : y % 10 = 4 ∨ y % 10 = 9 := by
      have hlt : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have hmod : (y % 10) % 5 = 4 := by
        have h : y % 10 % 5 = y % 5 := Nat.mod_mod_of_dvd y (by norm_num)
        rw [h, hy5]
      omega
    have hx10 : x % 10 = 4 ∨ x % 10 = 9 := by
      rw [hxy]
      exact hy10
    by_contra hlt
    push_neg at hlt
    interval_cases x <;> omega
