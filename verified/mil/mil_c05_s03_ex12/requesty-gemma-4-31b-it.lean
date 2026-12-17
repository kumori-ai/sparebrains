import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 12. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex12 (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  intro ⟨n, hn⟩
  use Finset.filter Q (Finset.range (n + 1))
  intro k
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · intro hQ
    exact ⟨hn k hQ, hQ⟩
  · intro hsk
    exact hsk.right
