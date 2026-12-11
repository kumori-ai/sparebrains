import Mathlib

open scoped Nat
open scoped Real

theorem algebra_amgm_sum1toneqn_prod1tonleq1 (a : ℕ → NNReal) (n : ℕ)
    (h₀ : ∑ x ∈ Finset.range n, a x = n) : ∏ x ∈ Finset.range n, a x ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_real_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hsumR : ∑ x ∈ Finset.range n, (a x : ℝ) = (n : ℝ) := by
      have h : ((∑ x ∈ Finset.range n, a x : NNReal) : ℝ) = ((n : NNReal) : ℝ) := by
        rw [h₀]
      push_cast at h
      exact h
    have hamgm := Real.geom_mean_le_arith_mean_weighted
      (s := Finset.range n) (w := fun _ => (n : ℝ)⁻¹) (z := fun i => (a i : ℝ))
      (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg n))
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_real_ne])
      (fun i _ => NNReal.coe_nonneg (a i))
    have hrhs : ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * (a i : ℝ) = 1 := by
      rw [← Finset.mul_sum, hsumR, inv_mul_cancel₀ hn_real_ne]
    rw [hrhs] at hamgm
    have aux : ∀ s : Finset ℕ,
        ∏ i ∈ s, (a i : ℝ) ^ ((n : ℝ)⁻¹) = (∏ i ∈ s, (a i : ℝ)) ^ ((n : ℝ)⁻¹) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, ih,
          Real.mul_rpow (NNReal.coe_nonneg (a x))
            (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg (a j))]
    have hprod_rpow := aux (Finset.range n)
    rw [hprod_rpow] at hamgm
    set P : ℝ := ∏ i ∈ Finset.range n, (a i : ℝ) with hPdef
    have hP_nonneg : 0 ≤ P :=
      Finset.prod_nonneg fun i _ => NNReal.coe_nonneg (a i)
    have hP_eq : P = (P ^ ((n : ℝ)⁻¹)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nonneg,
        inv_mul_cancel₀ hn_real_ne, Real.rpow_one]
    have hP_le : P ≤ 1 := by
      rw [hP_eq]
      calc (P ^ ((n : ℝ)⁻¹)) ^ n ≤ 1 ^ n :=
            pow_le_pow_left₀ (Real.rpow_nonneg hP_nonneg _) hamgm n
        _ = 1 := one_pow n
    have h1 : ((∏ x ∈ Finset.range n, a x : NNReal) : ℝ) ≤ 1 := by
      push_cast
      exact hP_le
    exact_mod_cast h1
