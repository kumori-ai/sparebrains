import Mathlib

open scoped Nat
open scoped Real

theorem induction_1pxpownlt1pnx (x : ℝ) (n : ℕ) (h₀ : -1 < x) (h₁ : 0 < n) :
    1 + ↑n * x ≤ (1 + x) ^ (n : ℕ) := by
  have key : ∀ k : ℕ, 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        have hx : (0 : ℝ) ≤ 1 + x := by linarith
        have hmul : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
          mul_le_mul_of_nonneg_right ih hx
        have hnn : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := by positivity
        have hexp : (1 + (k : ℝ) * x) * (1 + x)
            = 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by ring
        rw [hexp] at hmul
        rw [pow_succ]
        push_cast
        linarith
  exact key n
