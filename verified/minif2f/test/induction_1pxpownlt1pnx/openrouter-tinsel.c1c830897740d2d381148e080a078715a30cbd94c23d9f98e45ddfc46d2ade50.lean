import Mathlib

open scoped Nat
open scoped Real

theorem induction_1pxpownlt1pnx (x : ℝ) (n : ℕ) (h₀ : -1 < x) (h₁ : 0 < n) :
    1 + ↑n * x ≤ (1 + x) ^ (n : ℕ) := by
  have aux : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h1x : (0 : ℝ) ≤ 1 + x := by linarith
      have hsq : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      rw [pow_succ]
      push_cast
      nlinarith [hmul, hsq]
  exact aux n
