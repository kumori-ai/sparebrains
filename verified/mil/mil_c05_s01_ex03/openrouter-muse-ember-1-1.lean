import Mathlib

/-- Mathematics in Lean, Chapter 5 §1 (Irrational Roots), exercise 3. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s01_ex03 {m n p : ℕ} (coprime_mn : m.Coprime n) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro h
  have hp_pos : 0 < p := prime_p.pos
  have hpm : p ∣ m := by
    have hdvd : p ∣ m * m := by
      rw [← pow_two, h]
      exact ⟨n ^ 2, rfl⟩
    exact (prime_p.dvd_mul.mp hdvd).elim id id
  have hpm' := hpm
  obtain ⟨k, hk⟩ := hpm
  have h2 : p * (p * k ^ 2) = p * n ^ 2 := by
    rw [← h, hk]
    ring
  have h3 : p * k ^ 2 = n ^ 2 := Nat.mul_left_cancel hp_pos h2
  have hpn : p ∣ n := by
    have hdvd : p ∣ n * n := by
      rw [← pow_two, ← h3]
      exact ⟨k ^ 2, rfl⟩
    exact (prime_p.dvd_mul.mp hdvd).elim id id
  have hgcd : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm' hpn
  have hgcd1 : Nat.gcd m n = 1 := coprime_mn
  rw [hgcd1] at hgcd
  have hp1 : p = 1 := Nat.dvd_one.mp hgcd
  have hple := prime_p.two_le
  omega
