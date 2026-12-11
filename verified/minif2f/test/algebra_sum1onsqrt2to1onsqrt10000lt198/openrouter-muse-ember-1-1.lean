import Mathlib

open scoped Nat
open scoped Real

theorem algebra_sum1onsqrt2to1onsqrt10000lt198 :
    ∑ k ∈ Finset.Icc (2 : ℕ) 10000, 1 / Real.sqrt k < 198 := by
  have key : ∀ y : ℝ, 1 ≤ y → 1 / Real.sqrt y < 2 * (Real.sqrt y - Real.sqrt (y - 1)) := by
    intro y hy
    set a := Real.sqrt y with ha_def
    set b := Real.sqrt (y - 1) with hb_def
    have ha_pos : 0 < a := by
      rw [ha_def]
      exact Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = y := by
      rw [ha_def]
      exact Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = y - 1 := by
      rw [hb_def]
      exact Real.sq_sqrt (by linarith)
    have hab : b < a := by
      rw [ha_def, hb_def]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have h1 : (a - b) * (a + b) = 1 := by
      have heq : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      rw [heq, ha2, hb2]
      ring
    have hba : b / a < 1 := (div_lt_one ha_pos).mpr hab
    have h2 : (a + b) / a < 2 := by
      have heq : (a + b) / a = 1 + b / a := by
        rw [add_div, div_self (ne_of_gt ha_pos)]
      rw [heq]
      linarith
    have heq2 : (a - b) * ((a + b) / a) = 1 / a := by
      rw [← mul_div_assoc, h1]
    calc 1 / a = (a - b) * ((a + b) / a) := heq2.symm
      _ < (a - b) * 2 := mul_lt_mul_of_pos_left h2 (sub_pos.mpr hab)
      _ = 2 * (a - b) := by ring
  have main : ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 N, 1 / Real.sqrt k < 2 * (Real.sqrt N - 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      have hk := key (2 : ℝ) (by norm_num)
      have h1 : Real.sqrt ((2 : ℝ) - 1) = 1 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
      rw [h1] at hk
      simpa using hk
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (show 2 ≤ n + 1 by omega)]
      have hk := key ((n : ℝ) + 1) (by
        have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      have hcast2 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      rw [hcast2] at hk
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [ih, hk]
  have h10000 := main 10000 (by norm_num)
  have hsqrt : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
    have heq : ((10000 : ℕ) : ℝ) = (100 : ℝ) ^ 2 := by norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h10000
  linarith [h10000]
