import Mathlib

open scoped Nat
open scoped Real

theorem induction_prod1p1onk3le3m1onn (n : ℕ) (h₀ : 0 < n) :
    ∏ k ∈ Finset.Icc 1 n, (1 + (1 : ℝ) / k ^ 3) ≤ (3 : ℝ) - 1 / ↑n := by
  induction n, h₀ using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton, Nat.cast_one]
    norm_num
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by linarith)
    rw [Finset.prod_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    have hfactor_nonneg : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) ^ 3 := by positivity
    have step1 :
        (∏ k ∈ Finset.Icc 1 n, (1 + (1 : ℝ) / k ^ 3)) * (1 + 1 / ((n : ℝ) + 1) ^ 3)
          ≤ (3 - 1 / (n : ℝ)) * (1 + 1 / ((n : ℝ) + 1) ^ 3) :=
      mul_le_mul_of_nonneg_right ih hfactor_nonneg
    have step2 :
        (3 - 1 / (n : ℝ)) * (1 + 1 / ((n : ℝ) + 1) ^ 3) ≤ 3 - 1 / ((n : ℝ) + 1) := by
      have hdiff_eq :
          3 - 1 / ((n : ℝ) + 1) - (3 - 1 / (n : ℝ)) * (1 + 1 / ((n : ℝ) + 1) ^ 3)
            = ((n : ℝ) ^ 2 - (n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1) ^ 3) := by
        field_simp
        ring
      have hdiff_nonneg :
          0 ≤ ((n : ℝ) ^ 2 - (n : ℝ) + 2) / ((n : ℝ) * ((n : ℝ) + 1) ^ 3) := by
        apply div_nonneg
        · nlinarith [sq_nonneg ((n : ℝ) - 1)]
        · apply mul_nonneg (le_of_lt hn_pos)
          positivity
      have hnonneg :
          0 ≤ 3 - 1 / ((n : ℝ) + 1) - (3 - 1 / (n : ℝ)) * (1 + 1 / ((n : ℝ) + 1) ^ 3) := by
        rw [hdiff_eq]
        exact hdiff_nonneg
      linarith
    exact le_trans step1 step2
