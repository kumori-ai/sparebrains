import Mathlib

open scoped Nat
open scoped Real

/--
How many solutions does the equation $\sin \left( \frac{\pi}2 \cos x\right)=\cos \left( \frac{\pi}2 \sin x\right)$ have in the closed interval $[0,\pi]$?


$\textbf{(A) }0 \qquad \textbf{(B) }1 \qquad \textbf{(C) }2 \qquad \textbf{(D) }3\qquad \textbf{(E) }4$ -/
theorem amc12a_2021_p19 (S : Finset ℝ)
    (h₀ :
      ∀ x : ℝ,
        x ∈ S ↔
          0 ≤ x ∧
            x ≤ Real.pi ∧
              Real.sin (Real.pi / 2 * Real.cos x) = Real.cos (Real.pi / 2 * Real.sin x)) :
    S.card = 2 := by
  have hS : S = {0, Real.pi / 2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h₀ x]
    constructor
    · intro h
      obtain ⟨hx0, hxpi, heq⟩ := h
      have hsin_nonneg : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
      have hsin_le : Real.sin x ≤ 1 := Real.sin_le_one x
      have hcos_le : Real.cos x ≤ 1 := Real.cos_le_one x
      have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      have hb_mem :
          (Real.pi / 2 - Real.pi / 2 * Real.sin x) ∈
            Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · have hle : Real.pi / 2 * Real.sin x ≤ Real.pi / 2 * 1 :=
            mul_le_mul_of_nonneg_left hsin_le (by linarith [Real.pi_pos])
          linarith [Real.pi_pos]
        · have hge : 0 ≤ Real.pi / 2 * Real.sin x :=
            mul_nonneg (by linarith [Real.pi_pos]) hsin_nonneg
          linarith
      have heq2 :
          Real.sin (Real.pi / 2 * Real.cos x) =
            Real.sin (Real.pi / 2 - Real.pi / 2 * Real.sin x) := by
        rw [Real.sin_pi_div_two_sub]
        exact heq
      have hcos_nonneg : 0 ≤ Real.cos x := by
        by_contra hneg
        push_neg at hneg
        have ha_neg : Real.pi / 2 * Real.cos x < 0 :=
          mul_neg_of_pos_of_neg (by linarith [Real.pi_pos]) hneg
        have ha_gt : -Real.pi < Real.pi / 2 * Real.cos x := by
          have hge : Real.pi / 2 * (-1) ≤ Real.pi / 2 * Real.cos x :=
            mul_le_mul_of_nonneg_left hcos_ge (by linarith [Real.pi_pos])
          linarith [Real.pi_pos]
        have hsin_neg : Real.sin (Real.pi / 2 * Real.cos x) < 0 := by
          have hpos : 0 < Real.sin (-(Real.pi / 2 * Real.cos x)) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_neg] at hpos
          linarith
        have hcos_arg_nonneg : 0 ≤ Real.cos (Real.pi / 2 * Real.sin x) := by
          apply Real.cos_nonneg_of_mem_Icc
          constructor
          · have hge : 0 ≤ Real.pi / 2 * Real.sin x :=
              mul_nonneg (by linarith [Real.pi_pos]) hsin_nonneg
            linarith [Real.pi_pos]
          · have hle : Real.pi / 2 * Real.sin x ≤ Real.pi / 2 * 1 :=
              mul_le_mul_of_nonneg_left hsin_le (by linarith [Real.pi_pos])
            linarith
        linarith [heq, hsin_neg, hcos_arg_nonneg]
      have ha_mem :
          Real.pi / 2 * Real.cos x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · have hge : 0 ≤ Real.pi / 2 * Real.cos x :=
            mul_nonneg (by linarith [Real.pi_pos]) hcos_nonneg
          linarith [Real.pi_pos]
        · have hle : Real.pi / 2 * Real.cos x ≤ Real.pi / 2 * 1 :=
            mul_le_mul_of_nonneg_left hcos_le (by linarith [Real.pi_pos])
          linarith
      have hab : Real.pi / 2 * Real.cos x =
          Real.pi / 2 - Real.pi / 2 * Real.sin x :=
        Real.strictMonoOn_sin.injOn ha_mem hb_mem heq2
      have hcos_eq : Real.cos x = 1 - Real.sin x := by
        have h2 : Real.pi / 2 * Real.cos x = Real.pi / 2 * (1 - Real.sin x) := by
          rw [hab]; ring
        exact mul_left_cancel₀ (ne_of_gt (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)) h2
      have hsum : Real.sin x + Real.cos x = 1 := by linarith
      have hprod : Real.sin x * Real.cos x = 0 := by
        have hsq : (Real.sin x + Real.cos x) ^ 2 = 1 := by
          rw [hsum]; norm_num
        have hident : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq x
        have hexp : (Real.sin x + Real.cos x) ^ 2 =
            Real.sin x ^ 2 + Real.cos x ^ 2 + 2 * (Real.sin x * Real.cos x) := by ring
        linarith
      rcases mul_eq_zero.mp hprod with hsin0 | hcos0
      · left
        by_contra hxne
        have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxne)
        rcases lt_or_eq_of_le hxpi with hxlt | hxeq
        · have hpos := Real.sin_pos_of_pos_of_lt_pi hxpos hxlt
          linarith
        · rw [hxeq, Real.cos_pi] at hcos_nonneg
          norm_num at hcos_nonneg
      · right
        apply le_antisymm
        · by_contra hgt
          push_neg at hgt
          have hmem : (Real.pi - x) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
            constructor <;> linarith [Real.pi_pos, hxpi, hgt]
          have hpos := Real.cos_pos_of_mem_Ioo hmem
          rw [Real.cos_pi_sub] at hpos
          linarith
        · by_contra hlt
          push_neg at hlt
          have hmem : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
            constructor <;> linarith [Real.pi_pos, hx0, hlt]
          have hpos := Real.cos_pos_of_mem_Ioo hmem
          linarith
    · intro h
      rcases h with rfl | rfl
      · refine ⟨le_refl 0, by linarith [Real.pi_pos], ?_⟩
        simp [Real.cos_zero, Real.sin_zero, Real.sin_pi_div_two]
      · refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hS]
  exact Finset.card_pair (ne_of_lt (by linarith [Real.pi_pos]))
