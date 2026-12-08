import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_4x3m7y3neq2003 (x y : ℤ) : 4 * x ^ 3 - 7 * y ^ 3 ≠ 2003 := by
  intro h
  have hmod : ((4 * x ^ 3 - 7 * y ^ 3 : ℤ) : ZMod 7) = ((2003 : ℤ) : ZMod 7) := by
    rw [h]
  push_cast at hmod
  have h7 : (7 : ZMod 7) = 0 := by decide
  have h2003 : (2003 : ZMod 7) = 1 := by decide
  simp only [h7, h2003, zero_mul, sub_zero] at hmod
  have key : ∀ a : ZMod 7, 4 * a ^ 3 ≠ 1 := by decide
  exact key _ hmod
