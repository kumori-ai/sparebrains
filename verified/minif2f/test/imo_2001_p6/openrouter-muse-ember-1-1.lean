import Mathlib

open scoped Nat
open scoped Real

/--
Let $a > b > c > d$ be positive integers and suppose that \[ ac + bd = (b+d+a-c)(b+d-a+c).  \] Prove that $ab + cd$ is not prime. -/
theorem imo_2001_p6 (a b c d : ℤ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) (h₁ : d < c) (h₂ : c < b)
    (h₃ : b < a) (h₄ : a * c + b * d = (b + d + a - c) * (b + d - a + c)) :
    ¬Prime (a * b + c * d) := by
  obtain ⟨ha, hb, hc, hd⟩ := h₀
  have hca : c < a := lt_trans h₂ h₃
  have hdb : d < b := lt_trans h₁ h₂
  have hp_pos : 0 < a * b + c * d := by
    have h1 : 0 < a * b := mul_pos ha hb
    have h2 : 0 < c * d := mul_pos hc hd
    linarith
  have hEq : a ^ 2 - a * c + c ^ 2 = b ^ 2 + b * d + d ^ 2 := by
    linear_combination h₄
  intro hp
  have hdiv : (a * b + c * d) ∣ (b ^ 2 - c ^ 2) * (b ^ 2 + b * d + d ^ 2) := by
    refine ⟨a * b - c * d - b * c, ?_⟩
    linear_combination (-(b ^ 2)) * hEq
  have hb2_lt_p : b ^ 2 < a * b + c * d := by
    have h1 : 0 < (a - b) * b := mul_pos (sub_pos.mpr h₃) hb
    have h2 : 0 < c * d := mul_pos hc hd
    nlinarith
  rcases hp.dvd_mul.mp hdiv with hdiv1 | hdiv2
  · -- p ∣ b^2 - c^2, impossible by size
    have hpos_diff : 0 < b ^ 2 - c ^ 2 := by
      have h1 : 0 < (b - c) * (b + c) := mul_pos (sub_pos.mpr h₂) (by linarith)
      nlinarith
    have hlt_diff : b ^ 2 - c ^ 2 < a * b + c * d := by
      have h1 : 0 < c ^ 2 := pow_pos hc 2
      linarith
    rcases hdiv1 with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h
      push_neg at h
      have hle : (a * b + c * d) * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp_pos.le h
      linarith
    have hge : (a * b + c * d) * 1 ≤ (a * b + c * d) * k :=
      mul_le_mul_of_nonneg_left hk_pos hp_pos.le
    simp at hge
    linarith
  · -- p ∣ b^2 + bd + d^2
    rcases hdiv2 with ⟨k, hk⟩
    have hS_pos : 0 < b ^ 2 + b * d + d ^ 2 := by
      have h1 : 0 < b ^ 2 := pow_pos hb 2
      have h2 : 0 < b * d := mul_pos hb hd
      have h3 : 0 < d ^ 2 := pow_pos hd 2
      linarith
    have hbd_lt : b * d < b ^ 2 := by
      have h1 : 0 < b * (b - d) := mul_pos hb (sub_pos.mpr hdb)
      nlinarith
    have hd2_lt : d ^ 2 < b ^ 2 := by
      have h1 : 0 < (b - d) * (b + d) := mul_pos (sub_pos.mpr hdb) (by linarith)
      nlinarith
    have hS_lt : b ^ 2 + b * d + d ^ 2 < 3 * (a * b + c * d) := by
      linarith
    have hk_pos : 0 < k := by
      by_contra h
      push_neg at h
      have hle : (a * b + c * d) * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp_pos.le h
      linarith
    have hk_lt3 : k < 3 := by
      by_contra h
      push_neg at h
      have hge : (a * b + c * d) * 3 ≤ (a * b + c * d) * k :=
        mul_le_mul_of_nonneg_left h hp_pos.le
      linarith
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk1 | hk2
    · subst hk1
      simp at hk
      have hS_eq_p : b ^ 2 + b * d + d ^ 2 = a * b + c * d := hk
      have hA_eq_p : a ^ 2 - a * c + c ^ 2 = a * b + c * d := by
        rw [hEq]; exact hS_eq_p
      have hB : b * (a - b) = d * (b + d - c) := by
        linear_combination -hS_eq_p
      have hA : a * (b + c - a) = c * (c - d) := by
        linear_combination -hA_eq_p
      have hfactor : b + d - c < b := by linarith
      have hlt1 : b * (a - b) < b * d := by
        rw [hB]
        calc d * (b + d - c) < d * b := mul_lt_mul_of_pos_left hfactor hd
          _ = b * d := mul_comm _ _
      have ha_b_lt : a - b < d := by
        by_contra hnot
        have hle : d ≤ a - b := not_lt.mp hnot
        have hmul : b * d ≤ b * (a - b) := mul_le_mul_of_nonneg_left hle hb.le
        linarith
      have hcd_pos : 0 < c - d := sub_pos.mpr h₁
      have step1 : c * (c - d) < a * (c - d) := mul_lt_mul_of_pos_right hca hcd_pos
      have hfactor2 : c - d < b + c - a := by linarith
      have step2 : a * (c - d) < a * (b + c - a) := mul_lt_mul_of_pos_left hfactor2 ha
      linarith
    · subst hk2
      have hS_eq : b ^ 2 + b * d + d ^ 2 = 2 * (a * b + c * d) := by
        linear_combination hk
      have hB : d * (b + d - 2 * c) = b ^ 2 + 2 * b * (a - b) := by
        linear_combination hS_eq
      have hpos2 : 0 < 2 * b * (a - b) := by
        have h1 : 0 < b * (a - b) := mul_pos hb (sub_pos.mpr h₃)
        linarith
      have hb2_pos : 0 < b ^ 2 := pow_pos hb 2
      have hfactor_pos : 0 < b + d - 2 * c := by
        by_contra h
        push_neg at h
        have hle : d * (b + d - 2 * c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hd.le h
        linarith
      have hfactor_lt : b + d - 2 * c < b := by linarith
      have step1 : d * (b + d - 2 * c) < d * b := mul_lt_mul_of_pos_left hfactor_lt hd
      have step2 : d * b < b * b := mul_lt_mul_of_pos_right hdb hb
      have hb2 : b * b = b ^ 2 := by ring
      linarith
