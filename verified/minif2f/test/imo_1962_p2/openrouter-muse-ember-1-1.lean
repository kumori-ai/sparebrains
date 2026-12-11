import Mathlib

open scoped Nat
open scoped Real

/--
Determine all real numbers $x$ which satisfy the inequality: \[ \sqrt{3-x}-\sqrt{x+1}>\dfrac{1}{2} \] -/
theorem imo_1962_p2 :
    {x : ℝ | 0 ≤ 3 - x ∧ 0 ≤ x + 1 ∧ 1 / 2 < Real.sqrt (3 - x) - Real.sqrt (x + 1)} =
      Set.Ico (-1) (1 - Real.sqrt 31 / 8) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico]
  have hs2 : (Real.sqrt 31) ^ 2 = 31 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg _
  have h5 : (5 : ℝ) < Real.sqrt 31 := by
    have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 25 by norm_num)
      (show (25 : ℝ) < 31 by norm_num)
    have h25 : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h25] at h
  have hfact : (7 / 4 - 2 * x) ^ 2 - (x + 1) =
      4 * (x - (1 - Real.sqrt 31 / 8)) * (x - (1 + Real.sqrt 31 / 8)) := by
    linear_combination hs2 / 16
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    have hA2 : (Real.sqrt (3 - x)) ^ 2 = 3 - x := Real.sq_sqrt h1
    have hB2 : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt h2
    have hA0 : 0 ≤ Real.sqrt (3 - x) := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    have hgt : Real.sqrt (x + 1) + 1 / 2 < Real.sqrt (3 - x) := by linarith
    have hsq1 : (Real.sqrt (x + 1) + 1 / 2) ^ 2 < (Real.sqrt (3 - x)) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hgt)
        (show (0 : ℝ) < Real.sqrt (3 - x) + (Real.sqrt (x + 1) + 1 / 2) by linarith)]
    have hexpB : (Real.sqrt (x + 1) + 1 / 2) ^ 2 =
        (Real.sqrt (x + 1)) ^ 2 + Real.sqrt (x + 1) + 1 / 4 := by ring
    have hBlt : Real.sqrt (x + 1) < 7 / 4 - 2 * x := by
      linarith [hsq1, hexpB, hA2, hB2]
    have hxlt78 : x < 7 / 8 := by linarith [hBlt, hB0]
    have hsq2 : x + 1 < (7 / 4 - 2 * x) ^ 2 := by
      have hsq2' : (Real.sqrt (x + 1)) ^ 2 < (7 / 4 - 2 * x) ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hBlt)
          (show (0 : ℝ) < Real.sqrt (x + 1) + (7 / 4 - 2 * x) by linarith)]
      linarith [hsq2', hB2]
    have hprod : 0 < 4 * (x - (1 - Real.sqrt 31 / 8)) *
        (x - (1 + Real.sqrt 31 / 8)) := by
      linarith [hfact, hsq2]
    have hsecond : x - (1 + Real.sqrt 31 / 8) < 0 := by
      linarith [hxlt78, hs0]
    have hfirst : x - (1 - Real.sqrt 31 / 8) < 0 := by
      by_contra hc
      push_neg at hc
      have hle : 4 * (x - (1 - Real.sqrt 31 / 8)) *
          (x - (1 + Real.sqrt 31 / 8)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) hc) (by linarith)
      linarith
    constructor
    · linarith
    · linarith
  · intro h
    obtain ⟨hx1, hx2⟩ := h
    have h3x : 0 ≤ 3 - x := by linarith [hx2, hs0]
    have hx1' : 0 ≤ x + 1 := by linarith
    have hA2 : (Real.sqrt (3 - x)) ^ 2 = 3 - x := Real.sq_sqrt h3x
    have hB2 : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt hx1'
    have hA0 : 0 ≤ Real.sqrt (3 - x) := Real.sqrt_nonneg _
    have hB0 : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    have hxlt78 : x < 7 / 8 := by linarith [hx2, h5]
    have hpos : (0 : ℝ) < 7 / 4 - 2 * x := by linarith
    have hfirst_neg : x - (1 - Real.sqrt 31 / 8) < 0 := by linarith
    have hsecond_neg : x - (1 + Real.sqrt 31 / 8) < 0 := by linarith [hx2, hs0]
    have hprod : 0 < 4 * (x - (1 - Real.sqrt 31 / 8)) *
        (x - (1 + Real.sqrt 31 / 8)) :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by norm_num) hfirst_neg) hsecond_neg
    have hsq2 : x + 1 < (7 / 4 - 2 * x) ^ 2 := by
      linarith [hfact, hprod]
    have hBlt : Real.sqrt (x + 1) < 7 / 4 - 2 * x := by
      rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_lt_sqrt hx1' hsq2
    have hexpB : (Real.sqrt (x + 1) + 1 / 2) ^ 2 =
        (Real.sqrt (x + 1)) ^ 2 + Real.sqrt (x + 1) + 1 / 4 := by ring
    have hsq1 : (Real.sqrt (x + 1) + 1 / 2) ^ 2 < 3 - x := by
      linarith [hexpB, hB2, hBlt]
    have hlt : Real.sqrt (x + 1) + 1 / 2 < Real.sqrt (3 - x) := by
      have h := Real.sqrt_lt_sqrt
        (show (0 : ℝ) ≤ (Real.sqrt (x + 1) + 1 / 2) ^ 2 by positivity) hsq1
      rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ Real.sqrt (x + 1) + 1 / 2)] at h
    refine ⟨h3x, hx1', by linarith⟩
