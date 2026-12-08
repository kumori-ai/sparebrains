import Mathlib

open scoped Nat
open scoped Real

/-- What is the value of $$\frac{\log_2 80}{\log_{40}2}-\frac{\log_2 160}{\log_{20}2}?$$

$\textbf{(A) }0 \qquad \textbf{(B) }1 \qquad \textbf{(C) }\frac54 \qquad \textbf{(D) }2 \qquad \textbf{(E) }\log_2 5$ -/
theorem amc12b_2021_p9 :
    Real.log 80 / Real.log 2 / (Real.log 2 / Real.log 40) -
        Real.log 160 / Real.log 2 / (Real.log 2 / Real.log 20) =
      2 := by
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have h80 : Real.log 80 = 4 * Real.log 2 + Real.log 5 := by
    have h : (80 : ℝ) = 2 ^ 4 * 5 := by norm_num
    have h1 : ((2 : ℝ) ^ 4) ≠ 0 := by norm_num
    have h2 : (5 : ℝ) ≠ 0 := by norm_num
    simp only [h, Real.log_mul h1 h2, Real.log_pow, Nat.cast_ofNat]
  have h40 : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
    have h : (40 : ℝ) = 2 ^ 3 * 5 := by norm_num
    have h1 : ((2 : ℝ) ^ 3) ≠ 0 := by norm_num
    have h2 : (5 : ℝ) ≠ 0 := by norm_num
    simp only [h, Real.log_mul h1 h2, Real.log_pow, Nat.cast_ofNat]
  have h160 : Real.log 160 = 5 * Real.log 2 + Real.log 5 := by
    have h : (160 : ℝ) = 2 ^ 5 * 5 := by norm_num
    have h1 : ((2 : ℝ) ^ 5) ≠ 0 := by norm_num
    have h2 : (5 : ℝ) ≠ 0 := by norm_num
    simp only [h, Real.log_mul h1 h2, Real.log_pow, Nat.cast_ofNat]
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    have h : (20 : ℝ) = 2 ^ 2 * 5 := by norm_num
    have h1 : ((2 : ℝ) ^ 2) ≠ 0 := by norm_num
    have h2 : (5 : ℝ) ≠ 0 := by norm_num
    simp only [h, Real.log_mul h1 h2, Real.log_pow, Nat.cast_ofNat]
  have h2ne : Real.log 2 ≠ 0 := ne_of_gt h2pos
  have h40ne : (3 * Real.log 2 + Real.log 5) ≠ 0 :=
    ne_of_gt (add_pos (mul_pos (show (0 : ℝ) < 3 by norm_num) h2pos) h5pos)
  have h20ne : (2 * Real.log 2 + Real.log 5) ≠ 0 :=
    ne_of_gt (add_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) h2pos) h5pos)
  rw [h80, h40, h160, h20]
  field_simp [h2ne, h40ne, h20ne]
  ring
