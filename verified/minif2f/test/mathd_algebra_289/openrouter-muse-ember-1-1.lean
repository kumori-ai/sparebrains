import Mathlib

open scoped Nat
open scoped Real

/--
The two positive integer solutions of the equation $x^2 - mx + n = 0$ are $k$ and $t$, where $m$ and $n$ are both prime numbers and $k > t$. What is the value of $m^n + n^m + k^t + t^k$? -/
theorem mathd_algebra_289 (k t m n : ℕ) (h₀ : Nat.Prime m ∧ Nat.Prime n) (h₁ : t < k)
    (h₂ : (k ^ 2 : ℤ) - m * k + n = 0) (h₃ : (t ^ 2 : ℤ) - m * t + n = 0) :
    m ^ n + n ^ m + k ^ t + t ^ k = 20 := by
  obtain ⟨hm, hn⟩ := h₀
  have h₂' : (k : ℤ) ^ 2 - (m : ℤ) * (k : ℤ) + (n : ℤ) = 0 := by exact_mod_cast h₂
  have h₃' : (t : ℤ) ^ 2 - (m : ℤ) * (t : ℤ) + (n : ℤ) = 0 := by exact_mod_cast h₃
  have hdiff : ((k : ℤ) - (t : ℤ)) * ((k : ℤ) + (t : ℤ) - (m : ℤ)) = 0 := by
    linear_combination h₂' - h₃'
  have hkt : (t : ℤ) < (k : ℤ) := by exact_mod_cast h₁
  have hne : (k : ℤ) - (t : ℤ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hkt)
  have hsumZ : (k : ℤ) + (t : ℤ) = (m : ℤ) := by
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd h hne
    · linarith
  have hsum : k + t = m := by exact_mod_cast hsumZ
  have hprodZ : (n : ℤ) = (k : ℤ) * (t : ℤ) := by
    linear_combination h₃' - (t : ℤ) * hsumZ
  have hprod : n = k * t := by exact_mod_cast hprodZ
  have ht_pos : 0 < t := by
    by_contra h
    simp only [not_lt] at h
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hprod
    have hnpos := hn.pos
    omega
  have ht_dvd : t ∣ n := ⟨k, by rw [hprod, mul_comm]⟩
  have ht1 : t = 1 := by
    rcases hn.eq_one_or_self_of_dvd t ht_dvd with h | h
    · exact h
    · exfalso
      have h_eq : k * t = t := by
        rw [← hprod]
        exact h.symm
      have h_eq' : k * t = 1 * t := by rw [h_eq, one_mul]
      have hk1 : k = 1 :=
        mul_right_cancel₀ (Nat.pos_iff_ne_zero.mp ht_pos) h_eq'
      omega
  have hk_eq_n : k = n := by
    rw [ht1] at hprod
    simp at hprod
    exact hprod.symm
  have hm_eq : m = n + 1 := by
    have h : m = k + t := hsum.symm
    rw [h, hk_eq_n, ht1]
  rcases hn.eq_two_or_odd with hn2 | hnodd
  · have hk2 : k = 2 := by rw [hk_eq_n, hn2]
    have hm3 : m = 3 := by rw [hm_eq, hn2]
    subst ht1
    subst hk2
    subst hm3
    subst hn2
    norm_num
  · exfalso
    have hm_even : Even m := by
      rw [hm_eq]
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨r, hr⟩ := hm_even
    have h2dvd : 2 ∣ m := ⟨r, by rw [hr]; ring⟩
    have hm2 : m = 2 := by
      rcases hm.eq_one_or_self_of_dvd 2 h2dvd with h | h
      · simp at h
      · exact h.symm
    have hn1 : n = 1 := by omega
    have hlt := hn.one_lt
    omega
