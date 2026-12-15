import Mathlib

open BigOperators
open Finset

/-- Mathematics in Lean, Chapter 5 §3 (Infinitely Many Primes), exercise 12. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c05_s03_ex12 (Q : ℕ → Prop) [DecidablePred Q] :
    (∃ n, ∀ k, Q k → k ≤ n) → ∃ s : Finset ℕ, ∀ k, Q k ↔ k ∈ s := by
  intro h
  obtain ⟨n, hn⟩ := h
  let s : Finset ℕ := filter Q (range (n + 1))
  use s
  intro k
  constructor
  · intro hk
    have hkn : k ≤ n := hn k hk
    have hkr : k < n + 1 := Nat.lt_succ_of_le hkn
    exact mem_filter.mpr ⟨mem_range.mpr hkr, hk⟩
  · intro hs
    exact (mem_filter.mp hs).right
