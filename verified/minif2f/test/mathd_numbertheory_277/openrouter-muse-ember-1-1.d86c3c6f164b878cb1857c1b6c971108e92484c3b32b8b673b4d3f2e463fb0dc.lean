import Mathlib

open scoped Nat
open scoped Real

/--
The greatest common divisor of positive integers $m$ and $n$ is 6. The least common multiple of $m$ and $n$ is 126. What is the least possible value of $m+n$? -/
theorem mathd_numbertheory_277 :
    IsLeast
       {(m + n) | (m : ℕ) (n : ℕ) (h₀ : Nat.gcd m n = 6) (h₁ : Nat.lcm m n = 126)}
      60 := by
  refine ⟨?_, ?_⟩
  · exact ⟨18, 42, by decide, by decide, rfl⟩
  · intro x hx
    obtain ⟨m, n, hgcd, hlcm, rfl⟩ := hx
    have h6m : 6 ∣ m := by
      rw [← hgcd]
      exact Nat.gcd_dvd_left m n
    have h6n : 6 ∣ n := by
      rw [← hgcd]
      exact Nat.gcd_dvd_right m n
    obtain ⟨a, rfl⟩ := h6m
    obtain ⟨b, rfl⟩ := h6n
    have hprod : Nat.gcd (6 * a) (6 * b) * Nat.lcm (6 * a) (6 * b) = (6 * a) * (6 * b) :=
      Nat.gcd_mul_lcm _ _
    rw [hgcd, hlcm] at hprod
    have hab : a * b = 21 := by
      have h : 36 * (a * b) = 756 := by
        calc
          36 * (a * b) = (6 * a) * (6 * b) := by ring
          _ = 6 * 126 := hprod.symm
      omega
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        simp at hab
      · exact h
    have ha_le : a ≤ 21 := Nat.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
    interval_cases a <;> omega
