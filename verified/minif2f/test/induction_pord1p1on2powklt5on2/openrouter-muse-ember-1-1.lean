import Mathlib

open scoped Nat
open scoped Real

theorem induction_pord1p1on2powklt5on2 (n : ℕ) (h₀ : 0 < n) :
    ∏ k ∈ Finset.Icc 1 n, (1 + (1 : ℝ) / 2 ^ k) < 5 / 2 := by
  have key : ∀ m : ℕ, 4 ≤ m →
      ∏ k ∈ Finset.Icc 1 m, (1 + (1 : ℝ) / 2 ^ k) ≤ 5 / 2 * (1 - 1 / 2 ^ m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
        have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hIcc]
        norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
          Finset.mem_singleton]
    | succ m hm ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hpos : (0 : ℝ) ≤ 1 + (1 : ℝ) / 2 ^ (m + 1) := by positivity
        have hle := mul_le_mul_of_nonneg_right ih hpos
        refine hle.trans ?_
        have hpow : (1 : ℝ) / 2 ^ (m + 1) = (1 / 2 ^ m) / 2 := by
          rw [pow_succ, div_div]
        rw [hpow]
        nlinarith [sq_nonneg ((1 : ℝ) / 2 ^ m)]
  by_cases hn : 4 ≤ n
  · have h := key n hn
    have hpos : (0 : ℝ) < 1 / 2 ^ n := by positivity
    exact lt_of_le_of_lt h (by linarith [hpos])
  · have hn' : n < 4 := by omega
    interval_cases n
    · have hIcc : Finset.Icc 1 1 = {1} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_singleton]
        omega
      rw [hIcc]
      norm_num [Finset.prod_singleton]
    · have hIcc : Finset.Icc 1 2 = {1, 2} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hIcc]
      norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
        Finset.mem_singleton]
    · have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hIcc]
      norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
        Finset.mem_singleton]
