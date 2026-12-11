import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_4x3m7y3neq2003 (x y : ℤ) : 4 * x ^ 3 - 7 * y ^ 3 ≠ 2003 := by
  intro h
  have h' : ((4 * x ^ 3 - 7 * y ^ 3 : ℤ) : ZMod 7) = ((2003 : ℤ) : ZMod 7) := by
    rw [h]
  push_cast at h'
  have h1 : (2003 : ZMod 7) = 1 := by decide
  have h2 : (7 : ZMod 7) = 0 := by decide
  rw [h1, h2] at h'
  simp at h'
  have hall : ∀ a : ZMod 7, 4 * a ^ 3 ≠ 1 := by decide
  exact hall _ h'
