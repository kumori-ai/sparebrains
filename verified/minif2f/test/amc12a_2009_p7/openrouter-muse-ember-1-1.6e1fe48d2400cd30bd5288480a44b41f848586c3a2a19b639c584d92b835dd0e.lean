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
  have hdiff : a 2 - a 1 = a 3 - a 2 := h₁ 1
  rw [h₂, h₃, h₄] at hdiff
  have hx : x = 4 := by linarith
  have ha1 : a 1 = 5 := by rw [h₂, hx]; norm_num
  have ha2 : a 2 = 9 := by rw [h₃, hx]; norm_num
  have hD : ∀ k : ℕ, a (k + 2) - a (k + 1) = 4 := by
    intro k
    induction k with
    | zero =>
        show a 2 - a 1 = 4
        rw [ha1, ha2]; norm_num
    | succ k ih =>
        have h : a (k + 2) - a (k + 1) = a (k + 3) - a (k + 2) := h₁ (k + 1)
        show a (k + 3) - a (k + 2) = 4
        linarith
  have hformk : ∀ k : ℕ, a (k + 1) = 4 * ((k + 1 : ℕ) : ℝ) + 1 := by
    intro k
    induction k with
    | zero =>
        show a 1 = 4 * ((1 : ℕ) : ℝ) + 1
        rw [ha1]; norm_num
    | succ k ih =>
        have hd := hD k
        show a (k + 2) = 4 * ((k + 2 : ℕ) : ℝ) + 1
        push_cast
        push_cast at ih
        linarith
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : a 1 - a 0 = a 2 - a 1 := h₁ 0
    rw [ha1, ha2] at h0
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hf := hformk k
    rw [h₅] at hf
    have hkreal : (k : ℝ) = 501 := by
      push_cast at hf
      linarith
    have hk : k = 501 := by exact_mod_cast hkreal
    omega
