import Mathlib

open scoped Nat
open scoped Real

/-- Which of the following is the value of $\sqrt{\log_2{6}+\log_3{6}}?$

$\textbf{(A) } 1 \qquad\textbf{(B) } \sqrt{\log_5{6}} \qquad\textbf{(C) } 2 \qquad\textbf{(D) } \sqrt{\log_2{3}}+\sqrt{\log_3{2}} \qquad\textbf{(E) } \sqrt{\log_2{6}}+\sqrt{\log_3{6}}$ -/
theorem amc12b_2020_p13 :
    Real.sqrt (Real.log 6 / Real.log 2 + Real.log 6 / Real.log 3) =
      Real.sqrt (Real.log 3 / Real.log 2) + Real.sqrt (Real.log 2 / Real.log 3) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2ne : Real.log 2 ≠ 0 := h2.ne'
  have h3ne : Real.log 3 ≠ 0 := h3.ne'
  have ha : 0 < Real.log 3 / Real.log 2 := div_pos h3 h2
  have hb : 0 < Real.log 2 / Real.log 3 := div_pos h2 h3
  have hab : (Real.log 3 / Real.log 2) * (Real.log 2 / Real.log 3) = 1 := by
    field_simp
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  have hinside : Real.log 6 / Real.log 2 + Real.log 6 / Real.log 3 =
      2 + Real.log 3 / Real.log 2 + Real.log 2 / Real.log 3 := by
    rw [hlog6]
    field_simp
    ring
  have hsqrtmul : Real.sqrt (Real.log 3 / Real.log 2) *
      Real.sqrt (Real.log 2 / Real.log 3) = 1 := by
    rw [← Real.sqrt_mul ha.le, hab, Real.sqrt_one]
  have hsq : (Real.sqrt (Real.log 3 / Real.log 2) +
      Real.sqrt (Real.log 2 / Real.log 3)) ^ 2 =
      Real.log 6 / Real.log 2 + Real.log 6 / Real.log 3 := by
    rw [hinside]
    have hexp : (Real.sqrt (Real.log 3 / Real.log 2) +
        Real.sqrt (Real.log 2 / Real.log 3)) ^ 2 =
        (Real.sqrt (Real.log 3 / Real.log 2)) ^ 2 +
        (Real.sqrt (Real.log 2 / Real.log 3)) ^ 2 +
        2 * (Real.sqrt (Real.log 3 / Real.log 2) *
          Real.sqrt (Real.log 2 / Real.log 3)) := by ring
    rw [hexp, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, hsqrtmul]
    ring
  have hnonneg : 0 ≤ Real.sqrt (Real.log 3 / Real.log 2) +
      Real.sqrt (Real.log 2 / Real.log 3) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← hsq, Real.sqrt_sq hnonneg]
