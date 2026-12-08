import Mathlib

open scoped Nat
open scoped Real

theorem induction_sumkexp3eqsumksq (n : ℕ) :
    ∑ k ∈ Finset.range n, k ^ 3 = (∑ k ∈ Finset.range n, k) ^ 2 := by
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, k) * 2 + m = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc ((∑ k ∈ Finset.range m, k) + m) * 2 + (m + 1) = ((∑ k ∈ Finset.range m, k) * 2 + m) + (2 * m + 1) := by ring
        _ = m * m + (2 * m + 1) := by rw [ih]
        _ = (m + 1) * (m + 1) := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1), k ^ 3 = (∑ k ∈ Finset.range n, k ^ 3) + n ^ 3 :=
      Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (n + 1), k = (∑ k ∈ Finset.range n, k) + n :=
      Finset.sum_range_succ _ _
    rw [h1, h2, ih]
    have h := hsum n
    calc (∑ k ∈ Finset.range n, k) ^ 2 + n ^ 3 = (∑ k ∈ Finset.range n, k) ^ 2 + n * (n * n) := by ring
      _ = (∑ k ∈ Finset.range n, k) ^ 2 + n * ((∑ k ∈ Finset.range n, k) * 2 + n) := by rw [← h]
      _ = ((∑ k ∈ Finset.range n, k) + n) ^ 2 := by ring
