import Mathlib

open scoped Nat
open scoped Real

/-- How many integers are in the solution set of $|x-2|\leq5.6$ ? -/
theorem mathd_algebra_170 (S : Finset ℤ) (h₀ : ∀ n : ℤ, n ∈ S ↔ abs (n - 2) ≤ 5 + 6 / 10) :
    S.card = 11 := by
  have hS : S = Finset.Icc (-3) 7 := by
    ext n
    have h5 : (5 + 6 / 10 : ℤ) = 5 := by norm_num
    rw [h₀ n, h5, abs_le]
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  rw [hS, Int.card_Icc]
  norm_num
  omega
