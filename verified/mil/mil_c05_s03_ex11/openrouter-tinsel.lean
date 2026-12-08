import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 11. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex11 (Q : ℕ → Prop) :
    (∃ s : Finset ℕ, ∀ k, Q k → k ∈ s) → ∃ n, ∀ k, Q k → k < n := by
  intro h
  obtain ⟨s, hs⟩ := h
  refine ⟨s.sup id + 1, fun k hk => ?_⟩
  have hk_le : k ≤ s.sup id := by
    have h1 : id k ≤ s.sup id := Finset.le_sup (hs k hk)
    simpa using h1
  omega
