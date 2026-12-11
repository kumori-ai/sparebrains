import Mathlib

open scoped Nat
open scoped Real

theorem algebra_ineq_nto1onlt2m1on (n : ℕ) (h₀ : n > 1) : (n : ℝ) ^ ((1 : ℝ) / n) < 2 - 1 / n := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_real_pos
  set a := 2 - 1 / (n : ℝ) with ha_def
  have h1lt : (1 : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_real_pos]
    exact_mod_cast h₀
  have ha_pos : 0 < a := by
    rw [ha_def]
    linarith [h1lt]
  -- Bernoulli's inequality, proved by induction.
  have bernoulli : ∀ k : ℕ, ∀ x : ℝ, -1 ≤ x → 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp
    | succ k ih =>
      intro x hx
      have h1x : (0 : ℝ) ≤ 1 + x := by linarith
      have ih' := ih x hx
      have hmul : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
        mul_le_mul_of_nonneg_right ih' h1x
      have hge : 1 + ((k + 1 : ℕ) : ℝ) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hkx : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := mul_nonneg hk (sq_nonneg x)
        push_cast
        nlinarith [hkx]
      calc 1 + ((k + 1 : ℕ) : ℝ) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := hge
        _ ≤ (1 + x) ^ k * (1 + x) := hmul
        _ = (1 + x) ^ (k + 1) := by rw [pow_succ]
  -- The bound `n < 2 ^ (n - 1)` for `n ≥ 3`.
  have h2pow_all : ∀ m : ℕ, 3 ≤ m → m < 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hpow_eq : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
        have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [h1, pow_succ]
        ring
      rw [hpow_eq]
      omega
  have hpow_gt : (n : ℝ) < a ^ n := by
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos (by norm_num) hn_real_pos
    have hle1 : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one h2n_pos]
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hx : (-1 : ℝ) ≤ -(1 / (2 * (n : ℝ))) := by linarith [hle1]
    have hbern := bernoulli n (-(1 / (2 * (n : ℝ)))) hx
    have heq : 1 + (n : ℝ) * (-(1 / (2 * (n : ℝ)))) = 1 / 2 := by
      field_simp [hn_ne]
      ring
    rw [heq] at hbern
    have ha_eq : a = 2 * (1 + -(1 / (2 * (n : ℝ)))) := by
      rw [ha_def]
      field_simp [hn_ne]
      ring
    have ha_pow : a ^ n = (2 : ℝ) ^ n * (1 + -(1 / (2 * (n : ℝ)))) ^ n := by
      rw [ha_eq, mul_pow]
    by_cases hn2 : n = 2
    · subst hn2
      have ha_eq2 : a = 3 / 2 := by
        rw [ha_def]
        norm_num
      rw [ha_eq2]
      norm_num
    · have hn3 : 3 ≤ n := by omega
      have h2pow_nat : n < 2 ^ (n - 1) := h2pow_all n hn3
      have h2pow_real : (n : ℝ) < (2 : ℝ) ^ (n - 1) := by exact_mod_cast h2pow_nat
      calc (n : ℝ) < (2 : ℝ) ^ (n - 1) := h2pow_real
        _ = (2 : ℝ) ^ n * (1 / 2) := by
          have h : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
            rw [pow_succ]
            ring
          rw [h]
          ring
        _ ≤ (2 : ℝ) ^ n * (1 + -(1 / (2 * (n : ℝ)))) ^ n :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = a ^ n := by rw [ha_pow]
  have hb_pow : ((n : ℝ) ^ ((1 : ℝ) / n)) ^ n = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_real_pos.le]
    have hexp : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := one_div_mul_cancel hn_ne
    rw [hexp, Real.rpow_one]
  by_contra hnot
  push_neg at hnot
  have hle : a ^ n ≤ ((n : ℝ) ^ ((1 : ℝ) / n)) ^ n :=
    pow_le_pow_left₀ ha_pos.le hnot n
  rw [hb_pow] at hle
  exact (not_lt_of_ge hle) hpow_gt
