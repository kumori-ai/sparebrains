import Mathlib

open scoped Nat
open scoped Real

/--
Suppose $a$ and $b$ are positive integers such that the units digit of $a$ is $2$, the units digit of $b$ is $4$, and the greatest common divisor of $a$ and $b$ is $6$.

What is the smallest possible value of the least common multiple of $a$ and $b$? -/
theorem mathd_numbertheory_495 :
    IsLeast
      {(Nat.lcm a b) |
        (a : ℕ) (b : ℕ)
        (h₀ : 0 < a ∧ 0 < b)
        (h₁ : a % 10 = 2)
        (h₂ : b % 10 = 4)
        (h₃ : Nat.gcd a b = 6)}
      108 := by
  refine ⟨?_, ?_⟩
  · exact ⟨12, 54, by decide, by decide, by decide, by decide, by decide⟩
  · intro L hL
    obtain ⟨a, b, h₀, h₁, h₂, h₃, rfl⟩ := hL
    have hdvd_a : 6 ∣ a := by
      rw [← h₃]
      exact Nat.gcd_dvd_left a b
    have hdvd_b : 6 ∣ b := by
      rw [← h₃]
      exact Nat.gcd_dvd_right a b
    obtain ⟨x, rfl⟩ := hdvd_a
    obtain ⟨y, rfl⟩ := hdvd_b
    have hxpos : 0 < x := by omega
    have hypos : 0 < y := by omega
    have hgcdxy : Nat.gcd x y = 1 := by
      rw [Nat.gcd_mul_left] at h₃
      omega
    have hxmod : x % 5 = 2 := by omega
    have hymod : y % 5 = 4 := by omega
    have hlcm : Nat.lcm (6 * x) (6 * y) = 6 * (x * y) := by
      have hgl := Nat.gcd_mul_lcm (6 * x) (6 * y)
      rw [Nat.gcd_mul_left, hgcdxy] at hgl
      have h6 : 6 * Nat.lcm (6 * x) (6 * y) = 6 * (6 * (x * y)) := by
        calc 6 * Nat.lcm (6 * x) (6 * y) = 6 * 1 * Nat.lcm (6 * x) (6 * y) := by ring
          _ = 6 * x * (6 * y) := hgl
          _ = 6 * (6 * (x * y)) := by ring
      omega
    have hxy : 18 ≤ x * y := by
      by_contra hlt
      have hx2 : 2 ≤ x := by omega
      have hy4 : 4 ≤ y := by omega
      have hxlt : x < 7 := by
        by_contra hc
        have hc' : 7 ≤ x := by omega
        have hle : 7 * 4 ≤ x * y := Nat.mul_le_mul hc' hy4
        omega
      have hylt : y < 9 := by
        by_contra hc
        have hc' : 9 ≤ y := by omega
        have hle : 2 * 9 ≤ x * y := Nat.mul_le_mul hx2 hc'
        omega
      have hxeq : x = 2 := by omega
      have hyeq : y = 4 := by omega
      rw [hxeq, hyeq] at hgcdxy
      norm_num at hgcdxy
    rw [hlcm]
    omega
