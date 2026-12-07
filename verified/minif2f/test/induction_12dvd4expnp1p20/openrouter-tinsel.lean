import Mathlib

open scoped Nat
open scoped Real

theorem induction_12dvd4expnp1p20 (n : ℕ) : 12 ∣ 4 ^ (n + 1) + 20 := by
  induction n with
  | zero => exact ⟨2, by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨4 * k - 5, ?_⟩
    show 4 ^ (n + 1 + 1) + 20 = 12 * (4 * k - 5)
    rw [pow_succ]
    omega
