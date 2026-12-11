import Mathlib

open scoped Nat
open scoped Real

theorem induction_sumkexp3eqsumksq (n : ℕ) :
    ∑ k ∈ Finset.range n, k ^ 3 = (∑ k ∈ Finset.range n, k) ^ 2 := by
  have aux : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, k ^ 3 = (∑ k ∈ Finset.range n, k) ^ 2) ∧
      (∑ k ∈ Finset.range n, k) * 2 = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ m =>
        obtain ⟨ih1, ih2⟩ := ih
        have ih2' : (∑ k ∈ Finset.range (m + 1), k) * 2 = (m + 1) * m := by
          simpa using ih2
        constructor
        · show (∑ k ∈ Finset.range (m + 1 + 1), k ^ 3) =
            (∑ k ∈ Finset.range (m + 1 + 1), k) ^ 2
          rw [Finset.sum_range_succ (fun k => k ^ 3) (m + 1),
            Finset.sum_range_succ (fun k => k) (m + 1)]
          calc (∑ k ∈ Finset.range (m + 1), k ^ 3) + (m + 1) ^ 3
              = (∑ k ∈ Finset.range (m + 1), k) ^ 2 + (m + 1) ^ 3 := by
                rw [ih1]
            _ = (∑ k ∈ Finset.range (m + 1), k) ^ 2 +
                  ((m + 1) * m) * (m + 1) + (m + 1) ^ 2 := by ring
            _ = (∑ k ∈ Finset.range (m + 1), k) ^ 2 +
                  ((∑ k ∈ Finset.range (m + 1), k) * 2) * (m + 1) +
                  (m + 1) ^ 2 := by rw [ih2']
            _ = ((∑ k ∈ Finset.range (m + 1), k) + (m + 1)) ^ 2 := by ring
        · show (∑ k ∈ Finset.range (m + 1 + 1), k) * 2 =
            (m + 1 + 1) * ((m + 1 + 1) - 1)
          rw [Finset.sum_range_succ (fun k => k) (m + 1)]
          calc ((∑ k ∈ Finset.range (m + 1), k) + (m + 1)) * 2
              = (∑ k ∈ Finset.range (m + 1), k) * 2 + (m + 1) * 2 := by ring
            _ = (m + 1) * m + (m + 1) * 2 := by rw [ih2']
            _ = (m + 1 + 1) * (m + 1) := by ring
  exact (aux n).1
