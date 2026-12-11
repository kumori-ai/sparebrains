import Mathlib

open scoped Nat
open scoped Real

theorem induction_sumkexp3eqsumksq (n : ℕ) :
    ∑ k ∈ Finset.range n, k ^ 3 = (∑ k ∈ Finset.range n, k) ^ 2 := by
  have hsum : ∀ m : ℕ, 2 * (∑ k ∈ Finset.range m, k) + m = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc 2 * ((∑ k ∈ Finset.range m, k) + m) + (m + 1)
          = (2 * (∑ k ∈ Finset.range m, k) + m) + (2 * m + 1) := by ring
        _ = m * m + (2 * m + 1) := by rw [ih]
        _ = (m + 1) * (m + 1) := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    calc (∑ k ∈ Finset.range n, k) ^ 2 + n ^ 3
        = (∑ k ∈ Finset.range n, k) ^ 2 + n * (2 * (∑ k ∈ Finset.range n, k) + n) := by
          rw [hsum n]; ring
      _ = ((∑ k ∈ Finset.range n, k) + n) ^ 2 := by ring
