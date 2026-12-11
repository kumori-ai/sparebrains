import Mathlib

open scoped Nat
open scoped Real

/--
A positive integer $X$ is 2 more than a multiple of 3. Its units digit is the same as the units digit of a number that is 4 more than a multiple of 5. What is the smallest possible value of $X$? -/
theorem mathd_numbertheory_559 :
    IsLeast {x : ℕ | 0 < x ∧ x % 3 = 2 ∧ ∃ y, y % 5 = 4 ∧ x % 10 = y % 10} 14 := by
  refine ⟨⟨by norm_num, by norm_num, 4, by norm_num, by norm_num⟩, ?_⟩
  rintro x ⟨hxpos, hx3, y, hy5, hxy⟩
  have hy10lt : y % 10 < 10 := Nat.mod_lt y (by norm_num)
  have hmod : (y % 10) % 5 = 4 := by omega
  have hcases : y % 10 = 4 ∨ y % 10 = 9 := by omega
  have hx10 : x % 10 = 4 ∨ x % 10 = 9 := by
    rw [hxy]
    exact hcases
  rcases hx10 with h | h <;> omega
