import Mathlib

open scoped Nat
open scoped Real

/--
Two different prime numbers between $ 4$ and $ 18$ are chosen. When their sum is subtracted from their product, which of the following numbers could be obtained?

$ \textbf{(A)}\  21 \qquad \textbf{(B)}\  60\qquad \textbf{(C)}\ 119 \qquad \textbf{(D)}\  180\qquad \textbf{(E)}\ 231$ -/
theorem amc12_2000_p6 (p q : ℕ) (h₀ : Nat.Prime p ∧ Nat.Prime q) (h₁ : 4 ≤ p ∧ p ≤ 18)
    (h₂ : 4 ≤ q ∧ q ≤ 18) : ↑p * ↑q - (↑p + ↑q : ℤ) ≠ (194 : ℤ) := by
  obtain ⟨hp_prime, hq_prime⟩ := h₀
  obtain ⟨hp1, hp2⟩ := h₁
  obtain ⟨hq1, hq2⟩ := h₂
  have hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p <;> norm_num at hp_prime <;> norm_num
  have hq : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    interval_cases q <;> norm_num at hq_prime <;> norm_num
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
