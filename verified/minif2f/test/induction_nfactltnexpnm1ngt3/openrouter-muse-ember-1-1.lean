import Mathlib

open scoped Nat
open scoped Real

theorem induction_nfactltnexpnm1ngt3 (n : ℕ) (h₀ : 3 ≤ n) : n ! < n ^ (n - 1) := by
  induction n, h₀ using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      have h1 : n + 1 - 1 = n := by omega
      rw [h1, Nat.factorial_succ]
      calc (n + 1) * n ! < (n + 1) * n ^ (n - 1) :=
            mul_lt_mul_of_pos_left ih (by omega : 0 < n + 1)
        _ ≤ (n + 1) * (n + 1) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.zero_le n) (Nat.le_succ n) (n - 1))
              (Nat.zero_le (n + 1))
        _ = (n + 1) ^ n := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
