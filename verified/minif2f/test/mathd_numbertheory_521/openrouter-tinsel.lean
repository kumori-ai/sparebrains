import Mathlib

open scoped Nat
open scoped Real

/--
The product of two consecutive positive even integers is 288. What is the greater of the two integers? -/
theorem mathd_numbertheory_521 (m n : ℕ) (h₀ : Even m) (h₁ : Even n) (h₂ : m - n = 2)
    (h₃ : m * n = 288) : m = 18 := by
  have hm : m = n + 2 := by omega
  rw [hm] at h₃
  have hle : n ≤ 16 := by
    by_contra h
    have h1 : 17 * 19 ≤ n * (n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [mul_comm n (n + 2), h₃] at h1
    norm_num at h1
  have hge : 16 ≤ n := by
    by_contra h
    have h1 : n * (n + 2) ≤ 15 * 17 :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [mul_comm n (n + 2), h₃] at h1
    norm_num at h1
  omega
