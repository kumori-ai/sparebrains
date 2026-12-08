import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_4x3m7y3neq2003 (x y : ℤ) : 4 * x ^ 3 - 7 * y ^ 3 ≠ 2003 := by
  intro h
  have hmod : (4 * x ^ 3) % 7 = 1 := by
    have h1 : (4 * x ^ 3 - 7 * y ^ 3) % 7 = 1 := by
      rw [h]
      norm_num
    omega
  have hcube : x ^ 3 % 7 = (x % 7) ^ 3 % 7 := by
    have hcong : x ≡ x % 7 [ZMOD 7] := (Int.mod_modEq x 7).symm
    have hpow : x ^ 3 ≡ (x % 7) ^ 3 [ZMOD 7] := hcong.pow 3
    exact hpow
  have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    omega
  rcases hcases with hxr | hxr | hxr | hxr | hxr | hxr | hxr <;> rw [hxr] at hcube <;> norm_num at hcube <;> omega
