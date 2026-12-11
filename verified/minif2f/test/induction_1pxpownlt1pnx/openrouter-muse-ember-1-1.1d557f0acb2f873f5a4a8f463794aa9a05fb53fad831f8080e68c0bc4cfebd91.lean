import Mathlib

open scoped Nat
open scoped Real

theorem induction_1pxpownlt1pnx (x : ℝ) (n : ℕ) (h₀ : -1 < x) (h₁ : 0 < n) :
    1 + ↑n * x ≤ (1 + x) ^ (n : ℕ) := by
  have h : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        have hpos : (0 : ℝ) < 1 + x := by linarith
        have hmul : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
          mul_le_mul_of_nonneg_right ih hpos.le
        have hnn : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := by positivity
        have heq : (1 + (k : ℝ) * x) * (1 + x)
            = 1 + ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 := by
          push_cast
          ring
        calc 1 + ((k + 1 : ℕ) : ℝ) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := by
              rw [heq]
              linarith
          _ ≤ (1 + x) ^ k * (1 + x) := hmul
          _ = (1 + x) ^ (k + 1) := by rw [pow_succ]
  exact h n
