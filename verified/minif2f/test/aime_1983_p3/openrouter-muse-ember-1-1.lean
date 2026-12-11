import Mathlib

open scoped Nat
open scoped Real

/--
What is the product of the real roots of the equation \[x^2 + 18x + 30 = 2 \sqrt{x^2 + 18x + 45}\,\,?\] -/
theorem aime_1983_p3 (f : ℝ → ℝ)
    (h₀ : ∀ x, f x = x ^ 2 + (18 * x + 30) - 2 * Real.sqrt (x ^ 2 + (18 * x + 45)))
    (h₁ : Fintype (f ⁻¹' {0})) : ∏ x ∈ (f ⁻¹' {0}).toFinset, x = 20 := by
  have h61 : (Real.sqrt 61) ^ 2 = 61 := Real.sq_sqrt (by norm_num)
  have hpos61 : 0 < Real.sqrt 61 := Real.sqrt_pos.mpr (by norm_num)
  have hset : f ⁻¹' {0} = {-9 + Real.sqrt 61, -9 - Real.sqrt 61} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    rw [h₀ x]
    constructor
    · intro h
      have ht : 0 ≤ x ^ 2 + (18 * x + 45) := by
        by_contra hneg
        push_neg at hneg
        have hsqrt0 : Real.sqrt (x ^ 2 + (18 * x + 45)) = 0 :=
          Real.sqrt_eq_zero'.mpr (le_of_lt hneg)
        rw [hsqrt0] at h
        simp only [mul_zero, sub_zero] at h
        linarith
      have hu2 : (Real.sqrt (x ^ 2 + (18 * x + 45))) ^ 2 = x ^ 2 + (18 * x + 45) :=
        Real.sq_sqrt ht
      have hu_nonneg : 0 ≤ Real.sqrt (x ^ 2 + (18 * x + 45)) := Real.sqrt_nonneg _
      have hquad : (Real.sqrt (x ^ 2 + (18 * x + 45))) ^ 2
          - 2 * Real.sqrt (x ^ 2 + (18 * x + 45)) - 15 = 0 := by
        rw [hu2]
        linarith
      have hfact : (Real.sqrt (x ^ 2 + (18 * x + 45)) - 5)
          * (Real.sqrt (x ^ 2 + (18 * x + 45)) + 3) = 0 := by
        linear_combination hquad
      have hu5 : Real.sqrt (x ^ 2 + (18 * x + 45)) = 5 := by
        rcases mul_eq_zero.mp hfact with h1 | h1
        · linarith
        · linarith
      have ht25 : x ^ 2 + (18 * x + 45) = 25 := by
        rw [← hu2, hu5]
        norm_num
      have hx20 : x ^ 2 + 18 * x + 20 = 0 := by linarith
      have hfact2 : (x + 9 - Real.sqrt 61) * (x + 9 + Real.sqrt 61) = 0 := by
        linear_combination hx20 - h61
      rcases mul_eq_zero.mp hfact2 with h1 | h1
      · left
        linarith
      · right
        linarith
    · intro h
      rcases h with rfl | rfl
      · have ht25 : (-9 + Real.sqrt 61) ^ 2 + (18 * (-9 + Real.sqrt 61) + 45) = 25 := by
          linear_combination h61
        have hsqrt5 : Real.sqrt ((-9 + Real.sqrt 61) ^ 2
            + (18 * (-9 + Real.sqrt 61) + 45)) = 5 := by
          rw [ht25, show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [hsqrt5]
        linarith
      · have ht25 : (-9 - Real.sqrt 61) ^ 2 + (18 * (-9 - Real.sqrt 61) + 45) = 25 := by
          linear_combination h61
        have hsqrt5 : Real.sqrt ((-9 - Real.sqrt 61) ^ 2
            + (18 * (-9 - Real.sqrt 61) + 45)) = 5 := by
          rw [ht25, show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rw [hsqrt5]
        linarith
  have hne : (-9 + Real.sqrt 61) ≠ (-9 - Real.sqrt 61) := by
    intro h
    linarith
  have hfin : (f ⁻¹' {0}).toFinset = {-9 + Real.sqrt 61, -9 - Real.sqrt 61} := by
    ext y
    rw [Set.mem_toFinset, hset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hfin, Finset.prod_pair hne]
  linear_combination -h61
