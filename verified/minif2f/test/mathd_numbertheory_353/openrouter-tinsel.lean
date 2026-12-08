import Mathlib

open scoped Nat
open scoped Real

/-- Let $S = 2010 + 2011 + \cdots + 4018$. Compute the residue of $S$, modulo 2009. -/
theorem mathd_numbertheory_353 (s : ℕ) (h₀ : s = ∑ k ∈ Finset.Icc 2010 4018, k) : s % 2009 = 0 := by
  have hset : (Finset.range 2009).image (fun i => 2010 + i) = Finset.Icc 2010 4018 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨by omega, by omega⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨x - 2010, by omega, by omega⟩
  have h1 : s = ∑ i ∈ Finset.range 2009, (2010 + i) := by
    rw [h₀, ← hset]
    apply Finset.sum_image
    intro x _ y _ h
    dsimp only at h
    omega
  have key : ∀ n : ℕ, (∑ i ∈ Finset.range n, (2010 + i)) * 2 = n * (n + 4019) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have h3 : s * 2 = 12110252 := by
    rw [h1]
    exact key 2009
  omega
