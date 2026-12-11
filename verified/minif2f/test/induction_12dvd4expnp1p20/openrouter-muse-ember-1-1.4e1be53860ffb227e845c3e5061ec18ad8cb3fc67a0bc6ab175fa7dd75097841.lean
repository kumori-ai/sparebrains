import Mathlib

open scoped Nat
open scoped Real

theorem induction_12dvd4expnp1p20 (n : ℕ) : 12 ∣ 4 ^ (n + 1) + 20 := by
  induction n with
  | zero => exact ⟨2, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hpos : 0 < 4 ^ (k + 1) := pow_pos (by norm_num) _
    have hm2 : 2 ≤ m := by omega
    refine ⟨4 * m - 5, ?_⟩
    have hpow : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    rw [hpow]
    omega
