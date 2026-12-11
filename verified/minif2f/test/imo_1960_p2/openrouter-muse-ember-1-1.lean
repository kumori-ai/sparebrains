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
  simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    set s := Real.sqrt (1 + 2 * x) with hs_def
    have hs_nonneg : 0 ≤ s := by
      rw [hs_def]
      exact Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 + 2 * x := by
      rw [hs_def]
      exact Real.sq_sqrt h1
    have hdiv : 4 * x ^ 2 / (1 - s) ^ 2 = (s + 1) ^ 2 := by
      rw [div_eq_iff h2]
      have heq : (s + 1) ^ 2 * (1 - s) ^ 2 = (1 - s ^ 2) ^ 2 := by ring
      rw [heq, hs_sq]
      ring
    rw [hdiv] at h3
    have hs_lt : s < 7 / 2 := by
      have hexp : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      rw [hexp] at h3
      linarith
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hs1 : s = 1 := by
        rw [hs_def, hx0]
        simp
      apply h2
      rw [hs1]
      norm_num
    have hx_lt : x < 45 / 8 := by
      have hprod : 0 < (7 / 2 - s) * (7 / 2 + s) :=
        mul_pos (by linarith) (by linarith)
      have hexp2 : (7 / 2 - s) * (7 / 2 + s) = 49 / 4 - s ^ 2 := by ring
      rw [hexp2] at hprod
      linarith
    exact ⟨⟨by linarith, hx_lt⟩, hx_ne⟩
  · intro h
    obtain ⟨⟨hlo, hhi⟩, hx_ne⟩ := h
    have h1 : 0 ≤ 1 + 2 * x := by linarith
    set s := Real.sqrt (1 + 2 * x) with hs_def
    have hs_nonneg : 0 ≤ s := by
      rw [hs_def]
      exact Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 + 2 * x := by
      rw [hs_def]
      exact Real.sq_sqrt h1
    have h2 : (1 - s) ^ 2 ≠ 0 := by
      intro hz
      have h10 : 1 - s = 0 := by simpa using hz
      have hs1 : s = 1 := by linarith
      have hsq1 : s ^ 2 = 1 := by rw [hs1]; norm_num
      rw [hs_sq] at hsq1
      apply hx_ne
      linarith
    have hdiv : 4 * x ^ 2 / (1 - s) ^ 2 = (s + 1) ^ 2 := by
      rw [div_eq_iff h2]
      have heq : (s + 1) ^ 2 * (1 - s) ^ 2 = (1 - s ^ 2) ^ 2 := by ring
      rw [heq, hs_sq]
      ring
    have hs_lt : s < 7 / 2 := by
      have hlt : 1 + 2 * x < (7 / 2 : ℝ) ^ 2 := by
        have h49 : (7 / 2 : ℝ) ^ 2 = 49 / 4 := by norm_num
        rw [h49]
        linarith
      have hsqrtlt := Real.sqrt_lt_sqrt h1 hlt
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)] at hsqrtlt
      rw [hs_def]
      exact hsqrtlt
    have hineq : (s + 1) ^ 2 < 2 * x + 9 := by
      have hexp : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      rw [hexp]
      linarith
    exact ⟨h1, h2, by rw [hdiv]; exact hineq⟩
