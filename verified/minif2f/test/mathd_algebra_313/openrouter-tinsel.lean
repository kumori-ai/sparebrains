import Mathlib

open scoped Nat
open scoped Real

/--
Complex numbers are often used when dealing with alternating current (AC) circuits. In the equation $V = IZ$, $V$ is voltage, $I$ is current, and $Z$ is a value known as impedance. If $V = 1+i$ and $Z=2-i$, find $I$. -/
theorem mathd_algebra_313 (v i z : ℂ) (h₀ : v = i * z) (h₁ : v = 1 + Complex.I)
    (h₂ : z = 2 - Complex.I) : i = 1 / 5 + 3 / 5 * Complex.I := by
  have hz : (2 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre <;> norm_num at hre
  have h : i * (2 - Complex.I) = 1 + Complex.I := by
    rw [← h₂, ← h₀, h₁]
  have h2 : (1 / 5 + 3 / 5 * Complex.I : ℂ) * (2 - Complex.I) = 1 + Complex.I := by
    have step1 : (1 / 5 + 3 / 5 * Complex.I : ℂ) * (2 - Complex.I)
        = 2 / 5 + Complex.I - 3 / 5 * (Complex.I * Complex.I) := by ring
    have step2 : (2 / 5 + Complex.I - 3 / 5 * (Complex.I * Complex.I) : ℂ)
        = 2 / 5 + Complex.I - 3 / 5 * (-1) := by rw [Complex.I_mul_I]
    have step3 : (2 / 5 + Complex.I - 3 / 5 * (-1) : ℂ) = 1 + Complex.I := by ring
    exact step1.trans (step2.trans step3)
  exact mul_right_cancel₀ hz (h.trans h2.symm)
