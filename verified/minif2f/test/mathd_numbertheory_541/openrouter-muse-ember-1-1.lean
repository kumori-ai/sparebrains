import Mathlib

open scoped Nat
open scoped Real

/--
The product of two positive whole numbers is 2005. If neither number is 1, what is the sum of the two numbers? -/
theorem mathd_numbertheory_541 (m n : ℕ) (h₀ : 1 < m) (h₁ : 1 < n) (h₂ : m * n = 2005) :
    m + n = 406 := by
  have h401 : Nat.Prime 401 := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have hdvd : 401 ∣ m * n := ⟨5, by omega⟩
  rcases h401.dvd_mul.mp hdvd with hm | hn
  · obtain ⟨k, hk⟩ := hm
    have hkn : k * n = 5 := by
      have h : 401 * (k * n) = 401 * 5 := by
        calc
          401 * (k * n) = m * n := by rw [hk]; ring
          _ = 2005 := h₂
          _ = 401 * 5 := by norm_num
      exact Nat.mul_left_cancel (by norm_num) h
    have hk_dvd : k ∣ 5 := ⟨n, hkn.symm⟩
    rcases h5.eq_one_or_self_of_dvd k hk_dvd with hk1 | hk5
    · have hm_eq : m = 401 := by rw [hk, hk1, mul_one]
      have hn_eq : n = 5 := by
        rw [hk1] at hkn
        simpa using hkn
      omega
    · have hn_eq : n = 1 := by
        rw [hk5] at hkn
        omega
      omega
  · obtain ⟨k, hk⟩ := hn
    have hmk : m * k = 5 := by
      have h : 401 * (m * k) = 401 * 5 := by
        calc
          401 * (m * k) = m * n := by rw [hk]; ring
          _ = 2005 := h₂
          _ = 401 * 5 := by norm_num
      exact Nat.mul_left_cancel (by norm_num) h
    have hm_dvd : m ∣ 5 := ⟨k, hmk.symm⟩
    rcases h5.eq_one_or_self_of_dvd m hm_dvd with hm1 | hm5
    · omega
    · have hk_eq : k = 1 := by
        rw [hm5] at hmk
        omega
      have hn_eq : n = 401 := by rw [hk, hk_eq, mul_one]
      omega
