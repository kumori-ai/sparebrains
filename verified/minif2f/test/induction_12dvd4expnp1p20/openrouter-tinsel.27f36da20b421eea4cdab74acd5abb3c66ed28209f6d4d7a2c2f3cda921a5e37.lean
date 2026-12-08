import Mathlib

open scoped Nat
open scoped Real

theorem induction_12dvd4expnp1p20 (n : ℕ) : 12 ∣ 4 ^ (n + 1) + 20 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4 * m - 5, ?_⟩
    have hpow : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by
      rw [pow_succ]
      ring
    rw [hpow]
    omega
