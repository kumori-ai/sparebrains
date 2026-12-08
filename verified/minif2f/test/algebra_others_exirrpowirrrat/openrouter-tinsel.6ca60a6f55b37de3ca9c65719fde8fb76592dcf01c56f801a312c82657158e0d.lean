import Mathlib

open scoped Nat
open scoped Real

theorem algebra_others_exirrpowirrrat : ∃ a b, Irrational a ∧ Irrational b ∧ ¬Irrational (a ^ b) := by
  have hsqrt : Irrational (Real.sqrt 2) := by first | exact irrational_sqrt_two | exact Real.irrational_sqrt_two
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpow : (Real.sqrt 2) ^ (2 : ℝ) = (Real.sqrt 2) ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_cases h : Irrational ((Real.sqrt 2) ^ (Real.sqrt 2))
  · refine ⟨(Real.sqrt 2) ^ (Real.sqrt 2), Real.sqrt 2, h, hsqrt, ?_⟩
    have heq : ((Real.sqrt 2) ^ (Real.sqrt 2)) ^ (Real.sqrt 2) = 2 := by
      rw [← Real.rpow_mul (Real.sqrt_nonneg 2), hss, hpow, pow_two, hss]
    rw [heq]
    intro hirr
    first | exact hirr ⟨2, by norm_num⟩ | exact hirr ⟨2, by simp⟩
  · exact ⟨Real.sqrt 2, Real.sqrt 2, hsqrt, hsqrt, h⟩
