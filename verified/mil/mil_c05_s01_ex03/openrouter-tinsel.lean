import Mathlib

/-- Mathematics in Lean, Chapter 5 §1 (Irrational Roots), exercise 3. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s01_ex03 {m n p : ℕ} (coprime_mn : m.Coprime n) (prime_p : p.Prime) : m ^ 2 ≠ p * n ^ 2 := by
  intro h
  have hpm : p ∣ m := by
    have h1 : p ∣ m * m := by
      have h2 : p ∣ m ^ 2 := by
        rw [h]
        exact ⟨n ^ 2, rfl⟩
      rwa [pow_two] at h2
    rcases (Nat.Prime.dvd_mul prime_p).mp h1 with hm | hm <;> exact hm
  obtain ⟨a, ha⟩ := hpm
  have hpm' : p ∣ m := ⟨a, ha⟩
  have h2 : p * (p * a ^ 2) = p * n ^ 2 := by
    rw [← h, ha]
    ring
  have h3 : p * a ^ 2 = n ^ 2 := Nat.mul_left_cancel prime_p.pos h2
  have hpn : p ∣ n := by
    have h1 : p ∣ n * n := by
      have h2 : p ∣ n ^ 2 := ⟨a ^ 2, h3.symm⟩
      rwa [pow_two] at h2
    rcases (Nat.Prime.dvd_mul prime_p).mp h1 with hn | hn <;> exact hn
  have hgcd : Nat.gcd m n = 1 := coprime_mn
  have hpgcd : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm' hpn
  rw [hgcd] at hpgcd
  have hp_le : p ≤ 1 := Nat.le_of_dvd (by norm_num) hpgcd
  have hp_ge : 2 ≤ p := prime_p.two_le
  omega
