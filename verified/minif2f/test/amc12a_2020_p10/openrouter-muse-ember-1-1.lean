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
  have hn1 : (1 : ℝ) < n := by exact_mod_cast h₀
  have hn0 : (0 : ℝ) < n := by linarith
  have h16pos : 0 < Real.logb 16 (n : ℝ) := Real.logb_pos (by norm_num) hn1
  have h4pos : 0 < Real.logb 4 (n : ℝ) := Real.logb_pos (by norm_num) hn1
  set X : ℝ := Real.logb 2 (Real.logb 16 (n : ℝ)) with hXdef
  have hXeq : X = Real.logb 4 (Real.logb 4 (n : ℝ)) := h₁
  have hy_eq : (2 : ℝ) ^ X = Real.logb 16 (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) h16pos
  have hz_eq : (4 : ℝ) ^ X = Real.logb 4 (n : ℝ) := by
    rw [hXeq]
    exact Real.rpow_logb (by norm_num) (by norm_num) h4pos
  have hn16 : (16 : ℝ) ^ (Real.logb 16 (n : ℝ)) = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn0
  have hn4orig : (4 : ℝ) ^ (Real.logb 4 (n : ℝ)) = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hn0
  rw [← hy_eq] at hn16
  have hn4 : (4 : ℝ) ^ (Real.logb 4 (n : ℝ)) = (n : ℝ) := hn4orig
  rw [← hz_eq] at hn4
  have heq : (16 : ℝ) ^ ((2 : ℝ) ^ X) = (4 : ℝ) ^ ((4 : ℝ) ^ X) := by
    rw [hn16, hn4]
  have h2pow4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h2pow2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h16eq : (16 : ℝ) ^ ((2 : ℝ) ^ X) = (2 : ℝ) ^ (4 * (2 : ℝ) ^ X) := by
    rw [← h2pow4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h4eq : (4 : ℝ) ^ ((4 : ℝ) ^ X) = (2 : ℝ) ^ (2 * (4 : ℝ) ^ X) := by
    rw [← h2pow2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have heq2 : (2 : ℝ) ^ (4 * (2 : ℝ) ^ X) = (2 : ℝ) ^ (2 * (4 : ℝ) ^ X) := by
    rw [← h16eq, ← h4eq]
    exact heq
  have hexp : 4 * (2 : ℝ) ^ X = 2 * (4 : ℝ) ^ X := by
    have hlog := congrArg (Real.logb 2) heq2
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    exact hlog
  have hz_y : (4 : ℝ) ^ X = ((2 : ℝ) ^ X) ^ 2 := by
    have h1 : ((2 : ℝ) ^ X) ^ 2 = (2 : ℝ) ^ (2 * X) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ X) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Nat.cast_ofNat]
      rw [mul_comm X (2 : ℝ)]
    rw [h1, ← h2pow2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hypos : 0 < (2 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) X
  have hfact : (2 : ℝ) ^ X * (2 - (2 : ℝ) ^ X) = 0 := by
    have h : 4 * (2 : ℝ) ^ X = 2 * ((2 : ℝ) ^ X) ^ 2 := by
      rw [← hz_y]
      exact hexp
    linear_combination h / 2
  have hy2 : (2 : ℝ) ^ X = 2 := by
    rcases mul_eq_zero.mp hfact with h0 | h0
    · linarith
    · linarith
  have hz4 : (4 : ℝ) ^ X = 4 := by
    rw [hz_y, hy2]
    norm_num
  have hlog4n : Real.logb 4 (n : ℝ) = 4 := by
    rw [← hz_eq, hz4]
  have hn256r : (n : ℝ) = 256 := by
    have h44 : (4 : ℝ) ^ (4 : ℝ) = 256 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [← hn4orig, hlog4n, h44]
  have hn_nat : n = 256 := by exact_mod_cast hn256r
  rw [hn_nat]
  decide
