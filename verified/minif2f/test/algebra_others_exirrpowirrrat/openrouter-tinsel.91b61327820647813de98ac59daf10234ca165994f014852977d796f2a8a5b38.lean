import Mathlib

open scoped Nat
open scoped Real

theorem algebra_others_exirrpowirrrat : ∃ a b, Irrational a ∧ Irrational b ∧ ¬Irrational (a ^ b) := by
  classical
  by_cases h : Irrational (Real.sqrt 2 ^ Real.sqrt 2)
  · refine ⟨Real.sqrt 2 ^ Real.sqrt 2, Real.sqrt 2, h, irrational_sqrt_two, ?_⟩
    have heq : (Real.sqrt 2 ^ Real.sqrt 2) ^ Real.sqrt 2 = 2 := by
      rw [← Real.rpow_mul (Real.sqrt_nonneg 2),
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_two,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [heq]
    intro hirr
    exact hirr ⟨2, by norm_num⟩
  · exact ⟨Real.sqrt 2, Real.sqrt 2, irrational_sqrt_two, irrational_sqrt_two, h⟩
