import Mathlib

open scoped Nat
open scoped Real

/--
The product of two consecutive positive even integers is 288. What is the greater of the two integers? -/
theorem mathd_numbertheory_521 (m n : ℕ) (h₀ : Even m) (h₁ : Even n) (h₂ : m - n = 2)
    (h₃ : m * n = 288) : m = 18 := by
  have hm : m = n + 2 := by omega
  subst hm
  rw [mul_comm (n + 2) n] at h₃
  have hn16 : n ≤ 16 := by
    by_contra h
    push_neg at h
    have hge : 17 * 19 ≤ n * (n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hn15 : 15 ≤ n := by
    by_contra h
    push_neg at h
    have hle : n * (n + 2) ≤ 14 * 16 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases n <;> omega
