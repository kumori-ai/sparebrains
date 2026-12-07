import Mathlib

open scoped Nat
open scoped Real

/--
Let $ n$ be a positive integer such that $ \tfrac{1}{2}+{}\tfrac{1}{3}+{}\tfrac{1}{7}+{}\tfrac{1}{n}$ is an integer. Which of the following statements is [b]not[/b] true?

$ \textbf{(A)}\ 2\text{ divides }n \qquad
\textbf{(B)}\ 3\text{ divides }n \qquad
\textbf{(C)}\ 6\text{ divides }n \qquad
\textbf{(D)}\ 7\text{ divides }n \\
\textbf{(E)}\ n>84$ -/
theorem amc12b_2002_p4 (n : ℕ) (h₀ : 0 < n) (h₁ : ((1 : ℚ) / 2 + (1 : ℚ) / 3 + (1 : ℚ) / 7 + (1 : ℚ) / ↑n).den = 1) :
    n = 42 := by
  set q : ℚ := (1 : ℚ) / 2 + (1 : ℚ) / 3 + (1 : ℚ) / 7 + (1 : ℚ) / ↑n with hq_def
  have hden : q.den = 1 := h₁
  have hn_pos_q : (0 : ℚ) < ↑n := by exact_mod_cast h₀
  have hn_ne_q : (↑n : ℚ) ≠ 0 := ne_of_gt hn_pos_q
  have hq_eq_num : q = (q.num : ℚ) := by
    have h := Rat.num_div_den q
    rw [hden] at h
    simpa using h.symm
  have h1n_pos : (0 : ℚ) < (1 : ℚ) / ↑n := div_pos one_pos hn_pos_q
  have h1n_le_one : (1 : ℚ) / ↑n ≤ 1 := by
    rw [div_le_one hn_pos_q]
    exact_mod_cast h₀
  have hsum : (1 : ℚ) / 2 + (1 : ℚ) / 3 + (1 : ℚ) / 7 = 41 / 42 := by norm_num
  have hq_pos : 0 < q := by
    rw [hq_def]
    linarith [h1n_pos]
  have hq_lt_two : q < 2 := by
    rw [hq_def]
    linarith [h1n_le_one, hsum]
  have hk_pos : 0 < q.num := by
    have h : (0 : ℚ) < (q.num : ℚ) := by
      rw [← hq_eq_num]
      exact hq_pos
    exact_mod_cast h
  have hk_lt_two : q.num < 2 := by
    have h : (q.num : ℚ) < 2 := by
      rw [← hq_eq_num]
      exact hq_lt_two
    exact_mod_cast h
  have hk_eq : q.num = 1 := by omega
  have hq_one : q = 1 := by
    rw [hq_eq_num, hk_eq]
    norm_num
  have h1n : (1 : ℚ) / ↑n = 1 / 42 := by
    have h := hq_one
    rw [hq_def] at h
    linarith [h, hsum]
  have hn_eq : (↑n : ℚ) = 42 := by
    have h := (div_eq_div_iff hn_ne_q (show (42 : ℚ) ≠ 0 by norm_num)).mp h1n
    simpa using h.symm
  exact_mod_cast hn_eq
