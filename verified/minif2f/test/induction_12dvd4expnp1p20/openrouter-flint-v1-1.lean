import Mathlib

open scoped Nat
open scoped Real

theorem induction_12dvd4expnp1p20 (n : ℕ) : 12 ∣ 4 ^ (n + 1) + 20 := by
  -- Prove that 3 ∣ 4^n + 5
  have h3 : 3 ∣ 4 ^ n + 5 := by
    -- First, show that there exists k such that 4^n = 1 + 3*k
    have hpow : ∃ k, 4 ^ n = 1 + 3 * k := by
      induction n with
      | zero => use 0; norm_num
      | succ n ih =>
          rcases ih with ⟨k, hk⟩
          use 1 + 4 * k
          -- Show 4^(n+1) = 1 + 3*(1+4*k)
          rw [pow_succ]
          rw [hk]
          ring
    rcases hpow with ⟨k, hk⟩
    -- Now 4^n = 1 + 3*k, so 4^n + 5 = 6 + 3*k = 3*(2+k)
    use (2 + k)
    rw [hk]
    ring
  -- Show that 4^(n+1) + 20 = 4 * (4^n + 5)
  have hEq : 4 ^ (n + 1) + 20 = 4 * (4 ^ n + 5) := by
    rw [pow_succ]
    ring
  -- Rewrite the goal using hEq
  rw [hEq]
  -- Now goal: 12 ∣ 4 * (4^n + 5)
  -- Since 3 ∣ (4^n + 5), we have 4^n + 5 = 3*m
  rcases h3 with ⟨m, hm⟩
  use m
  -- Show 4 * (4^n + 5) = 12 * m
  rw [hm]
  ring
