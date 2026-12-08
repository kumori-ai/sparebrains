import Mathlib

open scoped Nat
open scoped Real

/--
Given a nonnegative real number $x,$ let $\langle x\rangle$ denote the fractional part of $x;$ that is, $\langle x\rangle=x-\lfloor x\rfloor,$ where $\lfloor x\rfloor$ denotes the greatest integer less than or equal to $x.$  Suppose that $a$ is positive, $\langle a^{-1}\rangle=\langle a^2\rangle,$ and $2< a^2< 3.$  Find the value of $a^{12}-144a^{-1}.$ -/
theorem aime_1997_p9 (a : ℝ) (h₀ : 0 < a)
    (h₁ : 1 / a - Int.floor (1 / a) = a ^ 2 - Int.floor (a ^ 2)) (h₂ : 2 < a ^ 2) (h₃ : a ^ 2 < 3) :
    a ^ 12 - 144 * (1 / a) = 233 := by
  have ha_gt_one : 1 < a := by
    by_contra hle
    push_neg at hle
    have hsq_le1 : a ^ 2 ≤ 1 := by
      rw [pow_two]
      have hle2 : a * a ≤ 1 * 1 := mul_le_mul hle hle h₀.le zero_le_one
      simpa using hle2
    linarith
  have hpos_inv : 0 < 1 / a := one_div_pos.mpr h₀
  have hlt_inv : 1 / a < 1 := (div_lt_one h₀).mpr ha_gt_one
  have hfloor_sq : Int.floor (a ^ 2) = 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor_inv : Int.floor (1 / a) = 0 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h_eq : 1 / a = a ^ 2 - 2 := by
    rw [hfloor_inv, hfloor_sq] at h₁
    push_cast at h₁
    linarith
  have ha_ne : a ≠ 0 := ne_of_gt h₀
  have hpoly : a ^ 3 - 2 * a - 1 = 0 := by
    have hmul : (1 / a) * a = (a ^ 2 - 2) * a := by rw [h_eq]
    rw [one_div_mul_cancel ha_ne] at hmul
    linear_combination -hmul
  have hfact : (a + 1) * (a ^ 2 - a - 1) = 0 := by linear_combination hpoly
  have hquad : a ^ 2 - a - 1 = 0 := by
    rcases mul_eq_zero.mp hfact with h | h
    · exfalso
      linarith
    · exact h
  have ha2 : a ^ 2 = a + 1 := by linarith
  have h_inv : 1 / a = a - 1 := by
    have hmul : (1 / a) * a = (a - 1) * a := by
      rw [one_div_mul_cancel ha_ne]
      linear_combination -ha2
    exact mul_right_cancel₀ ha_ne hmul
  have ha12 : a ^ 12 = 144 * a + 89 := by
    linear_combination (a ^ 10 + a ^ 9 + 2 * a ^ 8 + 3 * a ^ 7 + 5 * a ^ 6 + 8 * a ^ 5 + 13 * a ^ 4 + 21 * a ^ 3 + 34 * a ^ 2 + 55 * a + 89) * ha2
  rw [ha12, h_inv]
  ring
