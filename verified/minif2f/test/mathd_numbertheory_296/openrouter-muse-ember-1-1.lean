import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer, other than $1$, that is both a perfect cube and a perfect fourth power? -/
theorem mathd_numbertheory_296 : IsLeast {n : ℕ | 2 ≤ n ∧ ∃ x, x ^ 3 = n ∧ ∃ t, t ^ 4 = n} 4096 := by
  refine ⟨⟨by norm_num, 16, by norm_num, 8, by norm_num⟩, ?_⟩
  intro n hn
  obtain ⟨hn2, x, hx, t, ht⟩ := hn
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
  have h1le : 1 ≤ n.factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hn0).mp (by simpa using hp_dvd)
  have hpos : 0 < n.factorization p := by omega
  have h3eq : n.factorization p = 3 * x.factorization p := by
    rw [← hx, Nat.factorization_pow]
    simp
  have h4eq : n.factorization p = 4 * t.factorization p := by
    rw [← ht, Nat.factorization_pow]
    simp
  have h3 : 3 ∣ n.factorization p := ⟨x.factorization p, h3eq⟩
  have h4 : 4 ∣ n.factorization p := ⟨t.factorization p, h4eq⟩
  obtain ⟨a, ha⟩ := h3
  obtain ⟨b, hb⟩ := h4
  have hcop : Nat.Coprime 3 4 := by norm_num
  have h34b : 3 ∣ 4 * b := by
    rw [← hb, ha]
    exact dvd_mul_right 3 a
  have h3b : 3 ∣ b := hcop.dvd_of_dvd_mul_left h34b
  obtain ⟨c, hc⟩ := h3b
  have h12 : 12 ∣ n.factorization p := by
    refine ⟨c, ?_⟩
    rw [hb, hc]
    ring
  have h12le : 12 ≤ n.factorization p := Nat.le_of_dvd hpos h12
  have hp12dvd : p ^ 12 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hn0).mpr h12le
  have hle1 : p ^ 12 ≤ n := Nat.le_of_dvd (by omega) hp12dvd
  have hle2 : (2 : ℕ) ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp_prime.two_le 12
  calc
    4096 = 2 ^ 12 := by norm_num
    _ ≤ p ^ 12 := hle2
    _ ≤ n := hle1
