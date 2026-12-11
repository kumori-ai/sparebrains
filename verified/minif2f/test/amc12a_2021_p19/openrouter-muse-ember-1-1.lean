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
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS : S = {0, Real.pi / 2} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h₀ x]
    constructor
    · intro hx
      obtain ⟨hx0, hxpi, heq⟩ := hx
      have hsin_nonneg : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
      have hsin_le : Real.sin x ≤ 1 := Real.sin_le_one x
      have hpi2_nonneg : 0 ≤ Real.pi / 2 := by linarith
      have hcos_eq : Real.cos (Real.pi / 2 * Real.sin x)
          = Real.sin (Real.pi / 2 * (1 - Real.sin x)) := by
        rw [← Real.sin_pi_div_two_sub]
        congr 1
        ring
      rw [hcos_eq] at heq
      have hA_mem : Real.pi / 2 * Real.cos x
          ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · have h1 : Real.pi / 2 * (-1) ≤ Real.pi / 2 * Real.cos x :=
            mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hpi2_nonneg
          linarith
        · have h2 : Real.pi / 2 * Real.cos x ≤ Real.pi / 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one x) hpi2_nonneg
          linarith
      have hB_mem : Real.pi / 2 * (1 - Real.sin x)
          ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · have h1 : 0 ≤ Real.pi / 2 * (1 - Real.sin x) :=
            mul_nonneg hpi2_nonneg (by linarith)
          linarith
        · have h2 : Real.pi / 2 * (1 - Real.sin x) ≤ Real.pi / 2 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hpi2_nonneg
          linarith
      have hAB : Real.pi / 2 * Real.cos x = Real.pi / 2 * (1 - Real.sin x) :=
        Real.strictMonoOn_sin.injOn hA_mem hB_mem heq
      have hpi2_ne : Real.pi / 2 ≠ 0 := by linarith
      have hcos : Real.cos x = 1 - Real.sin x :=
        mul_left_cancel₀ hpi2_ne hAB
      have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq x
      rw [hcos] at hsc
      have hfactor : Real.sin x * (Real.sin x - 1) = 0 := by
        linear_combination hsc / 2
      have hx_mem : x ∈ Set.Icc 0 Real.pi := ⟨hx0, hxpi⟩
      rcases mul_eq_zero.mp hfactor with hs0 | hs1
      · left
        have hcosx : Real.cos x = Real.cos 0 := by
          simp [hcos, hs0]
        have h0_mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi :=
          ⟨le_refl 0, le_of_lt hpi⟩
        exact Real.strictAntiOn_cos.injOn hx_mem h0_mem hcosx
      · right
        have hs1' : Real.sin x = 1 := by linarith
        have hcos0 : Real.cos x = 0 := by
          rw [hcos, hs1']
          norm_num
        have hcosx : Real.cos x = Real.cos (Real.pi / 2) := by
          simp [hcos0, Real.cos_pi_div_two]
        have hpi2_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
          ⟨by linarith, by linarith⟩
        exact Real.strictAntiOn_cos.injOn hx_mem hpi2_mem hcosx
    · intro hx
      rcases hx with rfl | rfl
      · refine ⟨le_refl 0, le_of_lt hpi, ?_⟩
        simp [Real.sin_pi_div_two]
      · refine ⟨by linarith, by linarith, ?_⟩
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hS]
  apply Finset.card_pair
  have hpos : (0 : ℝ) < Real.pi / 2 := by linarith
  exact ne_of_lt hpos
