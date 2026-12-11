import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer, other than $1$, that is both a perfect cube and a perfect fourth power? -/
theorem mathd_numbertheory_296 : IsLeast {n : ℕ | 2 ≤ n ∧ ∃ x, x ^ 3 = n ∧ ∃ t, t ^ 4 = n} 4096 := by
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, 16, by norm_num, 8, by norm_num⟩
  · intro n hn
    obtain ⟨hn2, x, hx, t, ht⟩ := hn
    have hxt : x ^ 3 = t ^ 4 := by rw [hx, ht]
    have ht0 : t ≠ 0 := by
      intro h
      rw [h] at ht
      simp at ht
      omega
    have ht1 : t ≠ 1 := by
      intro h
      rw [h] at ht
      simp at ht
      omega
    have ht2 : 2 ≤ t := by omega
    have hfact : ∀ p, 3 * x.factorization p = 4 * t.factorization p := by
      intro p
      have h : (x ^ 3).factorization p = (t ^ 4).factorization p := by rw [hxt]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
      exact h
    have hdiv : ∀ p, 3 ∣ t.factorization p := by
      intro p
      have hdvd : 3 ∣ 4 * t.factorization p := by
        use x.factorization p
        exact (hfact p).symm
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) hdvd
    set a := ∏ p ∈ t.primeFactors, p ^ (t.factorization p / 3) with ha_def
    have ha3 : a ^ 3 = t := by
      rw [ha_def, ← Finset.prod_pow]
      have hprod : (∏ p ∈ t.primeFactors, (p ^ (t.factorization p / 3)) ^ 3)
          = ∏ p ∈ t.primeFactors, p ^ (t.factorization p) := by
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_mul, Nat.div_mul_cancel (hdiv p)]
      rw [hprod, ← Nat.support_factorization]
      exact Nat.factorization_prod_pow_eq_self ht0
    have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha3
      simp at ha3
      omega
    have ha1 : a ≠ 1 := by
      intro h
      rw [h] at ha3
      simp at ha3
      omega
    have ha2 : 2 ≤ a := by omega
    have hn_eq : n = a ^ 12 := by
      rw [← ht, ← ha3]
      ring
    rw [hn_eq]
    calc (4096 : ℕ) = 2 ^ 12 := by norm_num
      _ ≤ a ^ 12 := Nat.pow_le_pow_left ha2 12
