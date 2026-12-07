import Mathlib

open scoped Nat
open scoped Real

theorem algebra_ineq_nto1onlt2m1on (n : ℕ) (h₀ : n > 1) : (n : ℝ) ^ ((1 : ℝ) / n) < 2 - 1 / n := by
  have hn2_nat : 2 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2_nat
  have h1n : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  have hb_pos : (0 : ℝ) < 2 - 1 / n := by linarith
  have hb_ge : (3 : ℝ) / 2 ≤ 2 - 1 / n := by linarith
  have h32 : ∀ k : ℕ, 2 ≤ k → (k : ℝ) < (3 / 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      calc ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        _ ≤ (m : ℝ) * (3 / 2) := by linarith
        _ < (3 / 2) ^ m * (3 / 2) := mul_lt_mul_of_pos_right ih (by norm_num)
        _ = (3 / 2) ^ (m + 1) := by rw [pow_succ]
  have hn_lt_32 : (n : ℝ) < (3 / 2) ^ n := h32 n hn2_nat
  have h32_le : (3 / 2 : ℝ) ^ n ≤ (2 - 1 / n) ^ n :=
    pow_le_pow_left₀ (by norm_num) hb_ge n
  have hn_lt_pow : (n : ℝ) < (2 - 1 / n) ^ n := lt_of_lt_of_le hn_lt_32 h32_le
  have ha_pow : ((n : ℝ) ^ ((1 : ℝ) / n)) ^ n = (n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / n)) n,
      ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hn_ne, Real.rpow_one]
  by_contra hcon
  push_neg at hcon
  have hle : (2 - 1 / n) ^ n ≤ ((n : ℝ) ^ ((1 : ℝ) / n)) ^ n :=
    pow_le_pow_left₀ hb_pos.le hcon n
  rw [ha_pow] at hle
  exact (not_le_of_gt hn_lt_pow) hle
