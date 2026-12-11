import Mathlib

open scoped Nat
open scoped Real

/--
There is a unique positive integer $n$ larger than 1 such that \[\log_2{(\log_{16}{n})} = \log_4{(\log_4{n})}.\]
What is the sum of the digits of $n?$

$\textbf{(A) } 4 \qquad \textbf{(B) } 7 \qquad \textbf{(C) } 8 \qquad \textbf{(D) } 11 \qquad \textbf{(E) } 13$ -/
theorem amc12a_2020_p10 (n : ℕ) (h₀ : 1 < n)
    (h₁ : Real.logb 2 (Real.logb 16 n) = Real.logb 4 (Real.logb 4 n)) :
    (Nat.digits 10 n).sum = 13 := by
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hb_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_ne : Real.log 2 ≠ 0 := ne_of_gt hb_pos
  have ha_pos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have ha_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt ha_pos
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have h : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  simp only [Real.logb, hlog16, hlog4] at h₁
  have h4b_ne : (4 * Real.log 2) ≠ 0 := mul_ne_zero (by norm_num) hb_ne
  have h2b_ne : (2 * Real.log 2) ≠ 0 := mul_ne_zero (by norm_num) hb_ne
  rw [Real.log_div ha_ne h4b_ne, Real.log_div ha_ne h2b_ne] at h₁
  have hlog4b : Real.log (4 * Real.log 2) = 2 * Real.log 2 + Real.log (Real.log 2) := by
    rw [Real.log_mul (by norm_num) hb_ne, hlog4]
  have hlog2b : Real.log (2 * Real.log 2) = Real.log 2 + Real.log (Real.log 2) := by
    rw [Real.log_mul (by norm_num) hb_ne]
  rw [hlog4b, hlog2b] at h₁
  have hfactor :
      Real.log 2 * (Real.log (Real.log (n : ℝ)) -
        (3 * Real.log 2 + Real.log (Real.log 2))) = 0 := by
    have heq := (div_eq_div_iff hb_ne h2b_ne).mp h₁
    linarith [heq]
  have hc : Real.log (Real.log (n : ℝ)) =
      3 * Real.log 2 + Real.log (Real.log 2) := by
    rcases mul_eq_zero.mp hfactor with h | h
    · exact absurd h hb_ne
    · linarith
  have hRHS : 3 * Real.log 2 + Real.log (Real.log 2) =
      Real.log (8 * Real.log 2) := by
    rw [Real.log_mul (by norm_num) hb_ne]
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have h : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h, Real.log_pow]
      push_cast
      ring
    rw [h8]
  rw [hRHS] at hc
  have hlogn : Real.log (n : ℝ) = 8 * Real.log 2 := by
    have h := congrArg Real.exp hc
    rw [Real.exp_log ha_pos,
      Real.exp_log (mul_pos (by norm_num) hb_pos)] at h
    exact h
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    have h : (256 : ℝ) = 2 ^ 8 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  have hn256R : (n : ℝ) = 256 := by
    have h : Real.log (n : ℝ) = Real.log (256 : ℝ) := by rw [hlogn, hlog256]
    have h2 := congrArg Real.exp h
    rwa [Real.exp_log hn_pos,
      Real.exp_log (by norm_num : (0 : ℝ) < 256)] at h2
  have hn256 : n = 256 := by exact_mod_cast hn256R
  have h2 : Nat.digits 10 2 = [2] :=
    Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)
  have h25 : Nat.digits 10 25 = [5, 2] := by
    rw [Nat.digits_def' (b := 10) (n := 25) (by norm_num) (by norm_num)]
    simp only [show 25 % 10 = 5 from rfl, show 25 / 10 = 2 from rfl, h2]
  have h256d : Nat.digits 10 256 = [6, 5, 2] := by
    rw [Nat.digits_def' (b := 10) (n := 256) (by norm_num) (by norm_num)]
    simp only [show 256 % 10 = 6 from rfl, show 256 / 10 = 25 from rfl, h25]
  rw [hn256, h256d]
  rfl
