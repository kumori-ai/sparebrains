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
  have hq_int : q = (q.num : ℚ) := by
    have h := Rat.num_div_den q
    rw [h₁] at h
    simp at h
    exact h.symm
  have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast h₀
  have h1n_pos : (0 : ℚ) < 1 / (n : ℚ) := div_pos one_pos hn_q
  have hsum : (1 : ℚ) / 2 + (1 : ℚ) / 3 + (1 : ℚ) / 7 = 41 / 42 := by norm_num
  have hq_eq : q = 41 / 42 + 1 / (n : ℚ) := by
    rw [hq_def]
    linear_combination hsum
  have hq_pos : 0 < q := by
    rw [hq_eq]
    have h41 : (0 : ℚ) < 41 / 42 := by norm_num
    linarith
  have h1n_le : (1 : ℚ) / (n : ℚ) ≤ 1 := by
    rw [div_le_one hn_q]
    have h1n : 1 ≤ n := h₀
    exact_mod_cast h1n
  have hq_lt2 : q < 2 := by
    rw [hq_eq]
    linarith
  have hnum_pos : 0 < q.num := by
    have h : (0 : ℚ) < (q.num : ℚ) := by
      rw [← hq_int]
      exact hq_pos
    exact_mod_cast h
  have hnum_lt : q.num < 2 := by
    have h : (q.num : ℚ) < 2 := by
      rw [← hq_int]
      exact hq_lt2
    exact_mod_cast h
  have hnum_eq : q.num = 1 := by omega
  have hq_one : q = 1 := by
    rw [hq_int, hnum_eq]
    norm_num
  have h_eq : (1 : ℚ) / (n : ℚ) = 1 / 42 := by
    rw [hq_eq] at hq_one
    linarith
  have hn_eq_q : (n : ℚ) = 42 := by
    have h : (n : ℚ)⁻¹ = (42 : ℚ)⁻¹ := by
      simpa [one_div] using h_eq
    exact inv_inj.mp h
  exact_mod_cast hn_eq_q
