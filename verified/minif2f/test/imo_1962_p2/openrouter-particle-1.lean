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
  constructor
  · rintro ⟨h1, h2, hineq⟩
    have hxge : -1 ≤ x := by linarith
    have hA_nonneg : 0 ≤ Real.sqrt (3 - x) := Real.sqrt_nonneg _
    have hB_nonneg : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    have hA2 : (Real.sqrt (3 - x)) ^ 2 = 3 - x := Real.sq_sqrt h1
    have hB2 : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt h2
    have hA_gt : Real.sqrt (x + 1) + 1 / 2 < Real.sqrt (3 - x) := by linarith
    have hsq : (Real.sqrt (x + 1) + 1 / 2) ^ 2 < (Real.sqrt (3 - x)) ^ 2 := by
      have hpos1 : 0 < Real.sqrt (3 - x) - (Real.sqrt (x + 1) + 1 / 2) := by linarith
      have hpos2 : 0 < Real.sqrt (3 - x) + (Real.sqrt (x + 1) + 1 / 2) := by
        linarith [hA_nonneg, hB_nonneg]
      nlinarith [mul_pos hpos1 hpos2]
    have hL_gt_B : Real.sqrt (x + 1) < 7 / 4 - 2 * x := by
      nlinarith [hsq, hA2, hB2]
    have hLpos : 0 < 7 / 4 - 2 * x := by
      linarith [hB_nonneg, hL_gt_B]
    have hsq2 : (Real.sqrt (x + 1)) ^ 2 < (7 / 4 - 2 * x) ^ 2 := by
      have hpos1 : 0 < (7 / 4 - 2 * x) - Real.sqrt (x + 1) := by linarith
      have hpos2 : 0 < (7 / 4 - 2 * x) + Real.sqrt (x + 1) := by
        linarith [hB_nonneg, hLpos]
      nlinarith [mul_pos hpos1 hpos2]
    have hquad : 0 < 64 * x ^ 2 - 128 * x + 33 := by
      nlinarith [hsq2, hB2]
    have hx_lt_78 : x < 7 / 8 := by
      nlinarith [hLpos]
    let s : ℝ := Real.sqrt 31
    have hs_nonneg : 0 ≤ s := by
      dsimp [s]
      exact Real.sqrt_nonneg 31
    have hs2 : s ^ 2 = 31 := by
      dsimp [s]
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
    have hx_lt_r1 : x < 1 - s / 8 := by
      have hpos : 0 < 8 - 8 * x := by nlinarith
      have hsq_s : s ^ 2 < (8 - 8 * x) ^ 2 := by
        nlinarith [hquad, hs2]
      by_contra h
      push_neg at h
      have hle : (8 - 8 * x) ^ 2 ≤ s ^ 2 := by
        have hprod : 0 ≤ (s - (8 - 8 * x)) * (s + (8 - 8 * x)) := by
          apply mul_nonneg
          · linarith
          · linarith [hs_nonneg, hpos]
        nlinarith [hprod]
      nlinarith [hsq_s, hle]
    exact ⟨hxge, by simpa [s] using hx_lt_r1⟩
  · rintro ⟨hxge, hxlt⟩
    let s : ℝ := Real.sqrt 31
    have hs_nonneg : 0 ≤ s := by
      dsimp [s]
      exact Real.sqrt_nonneg 31
    have hs2 : s ^ 2 = 31 := by
      dsimp [s]
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
    have hr1_lt3 : 1 - s / 8 < 3 := by
      nlinarith [hs_nonneg]
    have hxle3 : x ≤ 3 := by linarith
    have h1 : 0 ≤ 3 - x := by linarith
    have h2 : 0 ≤ x + 1 := by linarith
    have hA_nonneg : 0 ≤ Real.sqrt (3 - x) := Real.sqrt_nonneg _
    have hB_nonneg : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg _
    have hA2 : (Real.sqrt (3 - x)) ^ 2 = 3 - x := Real.sq_sqrt h1
    have hB2 : (Real.sqrt (x + 1)) ^ 2 = x + 1 := Real.sq_sqrt h2
    have hx_lt_r1 : x < 1 - s / 8 := by simpa [s] using hxlt
    have hx_lt_78 : x < 7 / 8 := by
      have hs_gt_one : 1 < s := by
        nlinarith [hs_nonneg, hs2]
      nlinarith [hx_lt_r1, hs_gt_one]
    have hLpos : 0 < 7 / 4 - 2 * x := by nlinarith
    have hquad : 0 < 64 * x ^ 2 - 128 * x + 33 := by
      have hxr1 : x - (1 - s / 8) < 0 := by linarith
      have hxr2 : x - (1 + s / 8) < 0 := by
        have hs_nonneg' : 0 ≤ s / 8 := by positivity
        nlinarith [hx_lt_r1, hs_nonneg']
      have hprod : 0 < (x - (1 - s / 8)) * (x - (1 + s / 8)) := by
        have h1' : 0 < -(x - (1 - s / 8)) := by linarith
        have h2' : 0 < -(x - (1 + s / 8)) := by linarith
        nlinarith [mul_pos h1' h2']
      nlinarith [hprod, hs2]
    have hsq2 : (Real.sqrt (x + 1)) ^ 2 < (7 / 4 - 2 * x) ^ 2 := by
      nlinarith [hquad, hB2]
    have hL_gt_B : Real.sqrt (x + 1) < 7 / 4 - 2 * x := by
      by_contra h
      push_neg at h
      have hle : (7 / 4 - 2 * x) ^ 2 ≤ (Real.sqrt (x + 1)) ^ 2 := by
        have hprod : 0 ≤ (Real.sqrt (x + 1) - (7 / 4 - 2 * x)) * (Real.sqrt (x + 1) + (7 / 4 - 2 * x)) := by
          apply mul_nonneg
          · linarith
          · linarith [hB_nonneg, hLpos]
        nlinarith [hprod]
      nlinarith [hsq2, hle]
    have hsqA : (Real.sqrt (x + 1) + 1 / 2) ^ 2 < (Real.sqrt (3 - x)) ^ 2 := by
      nlinarith [hL_gt_B, hA2, hB2]
    have hA_gt : Real.sqrt (x + 1) + 1 / 2 < Real.sqrt (3 - x) := by
      by_contra h
      push_neg at h
      have hle : (Real.sqrt (3 - x)) ^ 2 ≤ (Real.sqrt (x + 1) + 1 / 2) ^ 2 := by
        have hprod : 0 ≤ (Real.sqrt (x + 1) + 1 / 2 - Real.sqrt (3 - x)) * (Real.sqrt (x + 1) + 1 / 2 + Real.sqrt (3 - x)) := by
          apply mul_nonneg
          · linarith
          · linarith [hB_nonneg, hA_nonneg]
        nlinarith [hprod]
      nlinarith [hsqA, hle]
    have : 1 / 2 < Real.sqrt (3 - x) - Real.sqrt (x + 1) := by linarith
    exact ⟨h1, h2, this⟩
