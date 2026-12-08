import Mathlib

open scoped Nat
open scoped Real

theorem induction_1pxpownlt1pnx (x : ℝ) (n : ℕ) (h₀ : -1 < x) (h₁ : 0 < n) :
    1 + ↑n * x ≤ (1 + x) ^ (n : ℕ) := by
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have key : ∀ m : ℕ, 1 + (m : ℝ) * x ≤ (1 + x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
          mul_le_mul_of_nonneg_right ih hx1.le
        have hnn : (0 : ℝ) ≤ (m : ℝ) * x ^ 2 := by positivity
        have hge : 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := by
          push_cast
          nlinarith [hnn]
        calc 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := hge
          _ ≤ (1 + x) ^ m * (1 + x) := hmul
          _ = (1 + x) ^ (m + 1) := (pow_succ (1 + x) m).symm
  exact key n
