import Mathlib

open scoped Nat
open scoped Real

/--
Complex numbers are often used when dealing with alternating current (AC) circuits. In the equation $V = IZ$, $V$ is voltage, $I$ is current, and $Z$ is a value known as impedance. If $V = 1+i$ and $Z=2-i$, find $I$. -/
theorem mathd_algebra_313 (v i z : ℂ) (h₀ : v = i * z) (h₁ : v = 1 + Complex.I)
    (h₂ : z = 2 - Complex.I) : i = 1 / 5 + 3 / 5 * Complex.I := by
  have h : i * (2 - Complex.I) = 1 + Complex.I := by
    rw [← h₂, ← h₀]
    exact h₁
  have hz : (2 - Complex.I) ≠ 0 := by
    intro hz0
    have hre := congrArg Complex.re hz0
    simp at hre
  have htarget : (1 / 5 + 3 / 5 * Complex.I) * (2 - Complex.I) = 1 + Complex.I := by
    linear_combination (-3 / 5 : ℂ) * Complex.I_mul_I
  exact mul_right_cancel₀ hz (by rw [h, htarget])
