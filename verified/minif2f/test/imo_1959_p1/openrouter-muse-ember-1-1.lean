import Mathlib

open scoped Nat
open scoped Real

/--
Prove that the fraction $ \dfrac{21n +{} 4}{14n +{} 3}$ is irreducible for every natural number $ n$. -/
theorem imo_1959_p1 (n : ℕ) (h₀ : 0 < n) : Nat.gcd (21 * n + 4) (14 * n + 3) = 1 := by
  have h1 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 21 * n + 4 :=
    Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 14 * n + 3 :=
    Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 2 * (21 * n + 4) :=
    dvd_mul_of_dvd_right h1 2
  have h4 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 3 * (14 * n + 3) :=
    dvd_mul_of_dvd_right h2 3
  have e1 : 2 * (21 * n + 4) = 42 * n + 8 := by ring
  have e2 : 3 * (14 * n + 3) = 42 * n + 9 := by ring
  rw [e1] at h3
  rw [e2] at h4
  have h5 := Nat.dvd_sub h4 h3
  have e3 : (42 * n + 9) - (42 * n + 8) = 1 := by omega
  rw [e3] at h5
  exact Nat.dvd_one.mp h5
