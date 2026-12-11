import Mathlib

open scoped Nat
open scoped Real

/--
A positive integer $X$ is 2 more than a multiple of 3. Its units digit is the same as the units digit of a number that is 4 more than a multiple of 5. What is the smallest possible value of $X$? -/
theorem mathd_numbertheory_559 :
    IsLeast {x : ℕ | 0 < x ∧ x % 3 = 2 ∧ ∃ y, y % 5 = 4 ∧ x % 10 = y % 10} 14 := by
  constructor
  · refine ⟨by norm_num, by norm_num, 14, by norm_num, by norm_num⟩
  · intro b hb
    obtain ⟨hbpos, hb3, y, hy5, hdigit⟩ := hb
    have hmod : (b % 10) % 5 = 4 := by
      calc (b % 10) % 5 = (y % 10) % 5 := by rw [hdigit]
        _ = y % 5 := Nat.mod_mod_of_dvd y (by norm_num)
        _ = 4 := hy5
    have hdlt : b % 10 < 10 := Nat.mod_lt b (by norm_num)
    have hdigit49 : b % 10 = 4 ∨ b % 10 = 9 := by omega
    by_contra hlt
    push_neg at hlt
    interval_cases b <;> norm_num at *
