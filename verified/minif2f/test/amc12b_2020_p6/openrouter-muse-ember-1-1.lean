import Mathlib

open scoped Nat
open scoped Real

/-- For all integers $n \geq 9,$ the value of
$$\frac{(n+2)!-(n+1)!}{n!}$$
is always which of the following?

$\textbf{(A) } \text{a multiple of }4 \qquad \textbf{(B) } \text{a multiple of }10 \qquad \textbf{(C) } \text{a prime number} \\ \textbf{(D) } \text{a perfect square} \qquad \textbf{(E) } \text{a perfect cube}$ -/
theorem amc12b_2020_p6 (n : ℕ) (h₀ : 9 ≤ n) : ∃ x : ℕ, (x : ℝ) ^ 2 = ((n + 2)! - (n + 1)!) / n ! := by
  refine ⟨n + 1, ?_⟩
  have hn : (n ! : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have h1 : ((n + 2)! : ℝ) = (n + 2) * (n + 1) * (n ! : ℝ) := by
    have hnat : (n + 2)! = (n + 2) * (n + 1) * n ! := by
      rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hnat]
    push_cast
    ring
  have h2 : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [h1, h2, eq_div_iff hn]
  push_cast
  ring
