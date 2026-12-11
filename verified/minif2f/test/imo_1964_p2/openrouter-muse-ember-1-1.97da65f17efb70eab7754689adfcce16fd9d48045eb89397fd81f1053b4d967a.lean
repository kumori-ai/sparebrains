import Mathlib

open scoped Nat
open scoped Real

/--
Suppose $a,b,c$ are the sides of a triangle. Prove that \[ a^2(b+c-a)+b^2(a+c-b)+c^2(a+b-c) \leq 3abc  \] -/
theorem imo_1964_p2 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : c < a + b) (h₂ : b < a + c)
    (h₃ : a < b + c) :
    a ^ 2 * (b + c - a) + b ^ 2 * (c + a - b) + c ^ 2 * (a + b - c) ≤ 3 * a * b * c := by
  obtain ⟨ha, hb, hc⟩ := h₀
  set x := b + c - a with hx
  set y := c + a - b with hy
  set z := a + b - c with hz
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hzpos : 0 < z := by linarith
  have key : 3 * a * b * c - (a ^ 2 * x + b ^ 2 * y + c ^ 2 * z)
      = (1 / 8) * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by
    rw [hx, hy, hz]
    ring
  have h1 : 0 ≤ x * (y - z) ^ 2 := mul_nonneg hxpos.le (sq_nonneg _)
  have h2 : 0 ≤ y * (z - x) ^ 2 := mul_nonneg hypos.le (sq_nonneg _)
  have h3 : 0 ≤ z * (x - y) ^ 2 := mul_nonneg hzpos.le (sq_nonneg _)
  linarith
