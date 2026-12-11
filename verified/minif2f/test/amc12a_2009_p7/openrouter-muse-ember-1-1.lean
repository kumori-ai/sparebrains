import Mathlib

open scoped Nat
open scoped Real

/--
The first three terms of an arithmetic sequence are $ 2x-{}3$, $ 5x-{}11$, and $ 3x+{}1$ respectively. The $ n$th term of the sequence is $ 2009$. What is $ n$?

$ \textbf{(A)}\ 255 \qquad
\textbf{(B)}\ 502 \qquad
\textbf{(C)}\ 1004 \qquad
\textbf{(D)}\ 1506 \qquad
\textbf{(E)}\ 8037$ -/
theorem amc12a_2009_p7 (x : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (h₁ : ∀ m, a (m + 1) - a m = a (m + 2) - a (m + 1)) (h₂ : a 1 = 2 * x - 3)
    (h₃ : a 2 = 5 * x - 11) (h₄ : a 3 = 3 * x + 1) (h₅ : a n = 2009) : n = 502 := by
  have h : a 2 - a 1 = a 3 - a 2 := h₁ 1
  rw [h₂, h₃, h₄] at h
  have hx : x = 4 := by linarith
  subst hx
  have ha1 : a 1 = 5 := by
    rw [h₂]
    norm_num
  have ha2 : a 2 = 9 := by
    rw [h₃]
    norm_num
  have hd : a 2 - a 1 = 4 := by
    rw [ha1, ha2]
    norm_num
  have hdiff : ∀ m, a (m + 1) - a m = 4 := by
    intro m
    induction m with
    | zero =>
      show a 1 - a 0 = 4
      have h0 : a 1 - a 0 = a 2 - a 1 := h₁ 0
      linarith
    | succ m ih =>
      show a (m + 2) - a (m + 1) = 4
      have hm : a (m + 1) - a m = a (m + 2) - a (m + 1) := h₁ m
      linarith
  have ha0 : a 0 = 1 := by
    have h0 := hdiff 0
    have h0' : a 1 - a 0 = 4 := h0
    linarith
  have hform : ∀ k, a k = a 0 + (k : ℝ) * 4 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      show a (k + 1) = a 0 + ((k + 1 : ℕ) : ℝ) * 4
      have hk := hdiff k
      push_cast
      linarith
  have hn := hform n
  rw [h₅, ha0] at hn
  have hnR : (n : ℝ) = (502 : ℕ) := by
    push_cast
    linarith
  exact Nat.cast_inj.mp hnR
