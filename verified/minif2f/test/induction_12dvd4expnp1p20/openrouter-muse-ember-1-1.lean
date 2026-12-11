import Mathlib

open scoped Nat
open scoped Real

theorem induction_12dvd4expnp1p20 (n : ℕ) : 12 ∣ 4 ^ (n + 1) + 20 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    use 4 * k - 5
    have hpow : (4 : ℕ) ^ (n + 1 + 1) = 4 * 4 ^ (n + 1) := by ring
    rw [hpow]
    omega
