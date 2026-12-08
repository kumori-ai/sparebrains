import Mathlib

open scoped Nat
open scoped Real

/--
Prove that the fraction $ \dfrac{21n +{} 4}{14n +{} 3}$ is irreducible for every natural number $ n$. -/
theorem imo_1959_p1 (n : ℕ) (h₀ : 0 < n) : Nat.gcd (21 * n + 4) (14 * n + 3) = 1 := by
  have h1 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 21 * n + 4 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 14 * n + 3 := Nat.gcd_dvd_right _ _
  have h1z : (Nat.gcd (21 * n + 4) (14 * n + 3) : ℤ) ∣ ((21 * n + 4 : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2z : (Nat.gcd (21 * n + 4) (14 * n + 3) : ℤ) ∣ ((14 * n + 3 : ℕ) : ℤ) := by
    exact_mod_cast h2
  obtain ⟨x, hx⟩ := h2z
  obtain ⟨y, hy⟩ := h1z
  have h3z : (Nat.gcd (21 * n + 4) (14 * n + 3) : ℤ) ∣ 1 := by
    refine ⟨3 * x - 2 * y, ?_⟩
    have hcalc : (1 : ℤ) = 3 * ((14 * n + 3 : ℕ) : ℤ) - 2 * ((21 * n + 4 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hcalc, hx, hy]
    ring
  have h3 : Nat.gcd (21 * n + 4) (14 * n + 3) ∣ 1 := by
    exact_mod_cast h3z
  exact Nat.dvd_one.mp h3
