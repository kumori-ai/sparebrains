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
  have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast h₀
  have hq_eq : q = (q.num : ℚ) := by
    have h := Rat.num_div_den q
    rw [h₁] at h
    simp at h
    exact h.symm
  have hsum : q = (41 : ℚ) / 42 + (1 : ℚ) / (n : ℚ) := by
    have hc : (1 : ℚ) / 2 + (1 : ℚ) / 3 + (1 : ℚ) / 7 = (41 : ℚ) / 42 := by norm_num
    rw [hq_def]
    linarith [hc]
  have hq_pos : 0 < q := by
    rw [hsum]
    have h1n_pos : (0 : ℚ) < (1 : ℚ) / (n : ℚ) := div_pos (by norm_num) hn_pos_q
    linarith
  have h1n_le : (1 : ℚ) / (n : ℚ) ≤ 1 := by
    have hn1_nat : 1 ≤ n := h₀
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1_nat
    have h := one_div_le_one_div_of_le (show (0 : ℚ) < 1 by norm_num) hn1
    simpa using h
  have hq_lt2 : q < 2 := by
    rw [hsum]
    linarith [h1n_le]
  have hnum_pos : 0 < q.num := by
    have h : (0 : ℚ) < (q.num : ℚ) := by
      rw [← hq_eq]
      exact hq_pos
    exact_mod_cast h
  have hnum_lt : q.num < 2 := by
    have h : (q.num : ℚ) < 2 := by
      rw [← hq_eq]
      exact hq_lt2
    exact_mod_cast h
  have hnum_eq : q.num = 1 := by omega
  have hq_one : q = 1 := by
    rw [hq_eq, hnum_eq]
    norm_num
  have heq : (41 : ℚ) / 42 + (1 : ℚ) / (n : ℚ) = 1 := by
    have h := hq_one
    rw [hsum] at h
    exact h
  have h_inv_eq : (1 : ℚ) / (n : ℚ) = 1 / 42 := by linarith [heq]
  have hn_eq_q : (n : ℚ) = 42 := by
    have h : (n : ℚ)⁻¹ = (42 : ℚ)⁻¹ := by
      simpa [one_div] using h_inv_eq
    exact inv_inj.mp h
  exact_mod_cast hn_eq_q
