import Mathlib

open scoped Nat
open scoped Real

/--
For what values of the variable $x$ does the following inequality hold: \[ \dfrac{4x^2}{(1-\sqrt{2x+1})^2}< 2x+9 \ ?  \] -/
theorem imo_1960_p2 :
    { x : ℝ |
      0 ≤ 1 + 2 * x ∧ (1 - Real.sqrt (1 + 2 * x)) ^ 2 ≠ 0 ∧
      4 * x ^ 2 / (1 - Real.sqrt (1 + 2 * x)) ^ 2 < 2 * x + 9 } = Set.Ico (-(1 / 2)) (45 / 8) \ {0} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_Ico, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    set s := Real.sqrt (1 + 2 * x) with hs_def
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 + 2 * x := Real.sq_sqrt (by linarith)
    have hnum : 4 * x ^ 2 = (1 - s) ^ 2 * (s + 1) ^ 2 := by
      have e : (1 - s) ^ 2 * (s + 1) ^ 2 = (1 - s ^ 2) ^ 2 := by ring
      rw [hs2] at e
      rw [e]
      ring
    have hdiv : 4 * x ^ 2 / (1 - s) ^ 2 = (s + 1) ^ 2 := by
      rw [hnum, mul_comm ((1 - s) ^ 2) ((s + 1) ^ 2), mul_div_assoc, div_self h2, mul_one]
    have hineq : (s + 1) ^ 2 < 2 * x + 9 := by
      rw [← hdiv]
      exact h3
    have hs_lt : s < 7 / 2 := by nlinarith [hineq, hs2]
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hs1 : s = 1 := by
        rw [hs_def, hx0]
        simp
      rw [hs1] at h2
      simp at h2
    refine ⟨⟨by linarith, ?_⟩, hx_ne⟩
    have hpos : 0 < (7 / 2 - s) * (7 / 2 + s) := mul_pos (by linarith) (by linarith)
    nlinarith [hs2, hpos]
  · rintro ⟨⟨h1, h2lt⟩, hx_ne⟩
    set s := Real.sqrt (1 + 2 * x) with hs_def
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 + 2 * x := Real.sq_sqrt (by linarith)
    have hnum : 4 * x ^ 2 = (1 - s) ^ 2 * (s + 1) ^ 2 := by
      have e : (1 - s) ^ 2 * (s + 1) ^ 2 = (1 - s ^ 2) ^ 2 := by ring
      rw [hs2] at e
      rw [e]
      ring
    have hden : (1 - s) ^ 2 ≠ 0 := by
      intro hd
      have h10 : 1 - s = 0 := by simpa using hd
      have hs1 : s = 1 := by linarith
      rw [hs1] at hs2
      apply hx_ne
      linarith
    have hdiv : 4 * x ^ 2 / (1 - s) ^ 2 = (s + 1) ^ 2 := by
      rw [hnum, mul_comm ((1 - s) ^ 2) ((s + 1) ^ 2), mul_div_assoc, div_self hden, mul_one]
    have hs_lt : s < 7 / 2 := by
      have hlt : 1 + 2 * x < (7 / 2 : ℝ) ^ 2 := by linarith
      have hsqrt := Real.sqrt_lt_sqrt (by linarith : (0 : ℝ) ≤ 1 + 2 * x) hlt
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)] at hsqrt
      exact hsqrt
    refine ⟨by linarith, hden, ?_⟩
    rw [hdiv]
    nlinarith [hs2, hs_lt]
