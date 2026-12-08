import Mathlib

open scoped Nat
open scoped Real

/--
The product of two consecutive positive even integers is 288. What is the greater of the two integers? -/
theorem mathd_numbertheory_521 (m n : ℕ) (h₀ : Even m) (h₁ : Even n) (h₂ : m - n = 2)
    (h₃ : m * n = 288) : m = 18 := by
  have hm_eq : m = n + 2 := by omega
  subst hm_eq
  have hprod : n * (n + 2) = 288 := by
    rw [mul_comm]
    exact h₃
  have hsq_nat : (n + 1) ^ 2 = 17 ^ 2 := by
    calc (n + 1) ^ 2 = n * (n + 2) + 1 := by ring
      _ = 288 + 1 := by rw [hprod]
      _ = 17 ^ 2 := by norm_num
  have hsq_int : ((n : ℤ) + 1) ^ 2 = (17 : ℤ) ^ 2 := by
    exact_mod_cast hsq_nat
  have hfact : ((n : ℤ) + 1 - 17) * ((n : ℤ) + 1 + 17) = 0 := by
    linear_combination hsq_int
  rcases mul_eq_zero.mp hfact with h | h
  · omega
  · omega
