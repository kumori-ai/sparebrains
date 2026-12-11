import Mathlib

open scoped Nat
open scoped Real

/-- Find $24^{-1} \pmod{11^2}$. That is, find the residue $b$ for which $24b \equiv 1\pmod{11^2}$.

Express your answer as an integer from $0$ to $11^2-1$, inclusive. -/
theorem mathd_numbertheory_233 (b : ZMod (11 ^ 2)) (h₀ : b = 24⁻¹) : b = 116 := by
  have h1 : (24 : ZMod (11 ^ 2)) * 116 = 1 := by decide
  have h24inv : (24 : ZMod (11 ^ 2)) * (24 : ZMod (11 ^ 2))⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd]
    have hv : (24 : ZMod (11 ^ 2)).val = 24 := by decide
    rw [hv]
    norm_num
  have h2 : (24 : ZMod (11 ^ 2))⁻¹ * 24 = 1 := by
    rw [mul_comm]
    exact h24inv
  rw [h₀]
  calc (24 : ZMod (11 ^ 2))⁻¹
      = (24 : ZMod (11 ^ 2))⁻¹ * ((24 : ZMod (11 ^ 2)) * 116) := by rw [h1, mul_one]
    _ = ((24 : ZMod (11 ^ 2))⁻¹ * 24) * 116 := by rw [mul_assoc]
    _ = 116 := by rw [h2, one_mul]
