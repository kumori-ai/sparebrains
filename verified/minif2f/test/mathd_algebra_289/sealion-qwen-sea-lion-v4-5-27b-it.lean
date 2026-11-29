import Mathlib

open scoped Nat
open scoped Real

/--
The two positive integer solutions of the equation $x^2 - mx + n = 0$ are $k$ and $t$, where $m$ and $n$ are both prime numbers and $k > t$. What is the value of $m^n + n^m + k^t + t^k$? -/
theorem mathd_algebra_289 (k t m n : ℕ) (h₀ : Nat.Prime m ∧ Nat.Prime n) (h₁ : t < k)
    (h₂ : (k ^ 2 : ℤ) - m * k + n = 0) (h₃ : (t ^ 2 : ℤ) - m * t + n = 0) :
    m ^ n + n ^ m + k ^ t + t ^ k = 20 := by
  have h_sum : (k : ℤ) + (t : ℤ) = (m : ℤ) := by
    have h_sub : (k : ℤ) ^ 2 - (t : ℤ) ^ 2 - (m : ℤ) * (k : ℤ) + (m : ℤ) * (t : ℤ) = 0 := by
      linarith
    have h_factor : ((k : ℤ) - (t : ℤ)) * ((k : ℤ) + (t : ℤ) - (m : ℤ)) = 0 := by
      ring_nf at h_sub ⊢
      linarith
    have h_ne : (k : ℤ) - (t : ℤ) ≠ 0 := by
      intro h
      have : (k : ℤ) = (t : ℤ) := by linarith
      have : k = t := by exact_mod_cast this
      linarith
    have h_eq : (k : ℤ) + (t : ℤ) - (m : ℤ) = 0 := by
      have h_or : (k : ℤ) - (t : ℤ) = 0 ∨ (k : ℤ) + (t : ℤ) - (m : ℤ) = 0 := by
        apply eq_zero_or_eq_zero_of_mul_eq_zero h_factor
      cases h_or with
      | inl h => contradiction
      | inr h => exact h
    linarith

  have h_prod : (k : ℤ) * (t : ℤ) = (n : ℤ) := by
    have h₂' : (k : ℤ) ^ 2 - (m : ℤ) * (k : ℤ) + (n : ℤ) = 0 := by exact_mod_cast h₂
    have h_subst : (k : ℤ) ^ 2 - ((k : ℤ) + (t : ℤ)) * (k : ℤ) + (n : ℤ) = 0 := by
      rw [← h_sum] at h₂'
      exact h₂'
    have h_simp : (n : ℤ) = (k : ℤ) * (t : ℤ) := by
      ring_nf at h_subst ⊢
      linarith
    linarith

  have h_t_eq_1 : t = 1 := by
    have h_n_prime : Nat.Prime n := h₀.2
    have h_k_t_n : k * t = n := by exact_mod_cast h_prod
    have h_t_dvd_n : t ∣ n := by
      use k
      linarith
    have h_t_cases : t = 1 ∨ t = n := by
      exact Nat.Prime.eq_one_or_self_of_dvd h_n_prime t h_t_dvd_n
    cases h_t_cases with
    | inl h => exact h
    | inr h =>
      have h_t_n : t = n := h
      have h_k_n : k * n = n := by rw [h_t_n] at h_k_t_n; exact h_k_t_n
      have h_k_1 : k = 1 := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.Prime.pos h_n_prime)
        linarith
      have h_contra : n < 1 := by
        rw [h_t_n, h_k_1] at h₁
        exact h₁
      have h_n_ge_2 : n ≥ 2 := Nat.Prime.two_le h_n_prime
      linarith

  have h_k_eq_n : k = n := by
    have h_k_t_n : k * t = n := by exact_mod_cast h_prod
    rw [h_t_eq_1] at h_k_t_n
    norm_num at h_k_t_n ⊢
    <;> linarith

  have h_m_eq_n_plus_1 : m = n + 1 := by
    have h_sum_nat : k + t = m := by exact_mod_cast h_sum
    rw [h_k_eq_n, h_t_eq_1] at h_sum_nat
    norm_num at h_sum_nat ⊢
    <;> linarith

  have h_n_eq_2 : n = 2 := by
    have h_m_prime : Nat.Prime m := h₀.1
    have h_n_prime : Nat.Prime n := h₀.2
    have h_m_eq : m = n + 1 := h_m_eq_n_plus_1
    have h_n_plus_1_prime : Nat.Prime (n + 1) := by rw [← h_m_eq]; exact h_m_prime
    have h_n_ge_2 : n ≥ 2 := Nat.Prime.two_le h_n_prime
    by_contra h
    have h_n_gt_2 : n > 2 := by omega
    have h_n_odd : n % 2 = 1 := by
      have h_mod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      cases h_mod with
      | inl h_even =>
        have h_2_dvd : 2 ∣ n := by omega
        have h_n_eq_2 : n = 2 := by
          have h_cases : 2 = 1 ∨ 2 = n := Nat.Prime.eq_one_or_self_of_dvd h_n_prime 2 h_2_dvd
          cases h_cases with
          | inl => omega
          | inr => linarith
        contradiction
      | inr => assumption
    have h_n_plus_1_even : (n + 1) % 2 = 0 := by omega
    have h_2_dvd : 2 ∣ n + 1 := by omega
    have h_n_plus_1_eq_2 : n + 1 = 2 := by
      have h_cases : 2 = 1 ∨ 2 = n + 1 := Nat.Prime.eq_one_or_self_of_dvd h_n_plus_1_prime 2 h_2_dvd
      cases h_cases with
      | inl => omega
      | inr => linarith
    omega

  have h_m_eq_3 : m = 3 := by
    rw [h_m_eq_n_plus_1, h_n_eq_2]
    <;> norm_num

  have h_k_eq_2 : k = 2 := by
    rw [h_k_eq_n, h_n_eq_2]
    <;> norm_num

  have h_t_eq_1_val : t = 1 := h_t_eq_1

  norm_num [h_n_eq_2, h_m_eq_3, h_k_eq_2, h_t_eq_1_val]
  <;> try omega
