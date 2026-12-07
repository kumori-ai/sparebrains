import Mathlib

open scoped Nat
open scoped Real

/--
Given a nonnegative real number $x,$ let $\langle x\rangle$ denote the fractional part of $x;$ that is, $\langle x\rangle=x-\lfloor x\rfloor,$ where $\lfloor x\rfloor$ denotes the greatest integer less than or equal to $x.$  Suppose that $a$ is positive, $\langle a^{-1}\rangle=\langle a^2\rangle,$ and $2< a^2< 3.$  Find the value of $a^{12}-144a^{-1}.$ -/
theorem aime_1997_p9 (a : ℝ) (h₀ : 0 < a)
    (h₁ : 1 / a - Int.floor (1 / a) = a ^ 2 - Int.floor (a ^ 2)) (h₂ : 2 < a ^ 2) (h₃ : a ^ 2 < 3) :
    a ^ 12 - 144 * (1 / a) = 233 := by
  have ha_ne : a ≠ 0 := ne_of_gt h₀
  have ha1 : 1 < a := by
    by_contra hle
    push_neg at hle
    have hprod : 0 ≤ a * (1 - a) := mul_nonneg (le_of_lt h₀) (by linarith)
    nlinarith [h₂, hle, hprod]
  have h_inv_pos : 0 < 1 / a := one_div_pos.mpr h₀
  have h_inv_lt1 : 1 / a < 1 := by
    rw [div_lt_one h₀]
    exact ha1
  have hfloor0 : Int.floor (1 / a) = 0 := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hfloor2 : Int.floor (a ^ 2) = 2 := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have h_eq1 : 1 / a = a ^ 2 - 2 := by
    have h := h₁
    rw [hfloor0, hfloor2] at h
    push_cast at h
    linarith
  have h_cube : a ^ 3 - 2 * a - 1 = 0 := by
    have hmul : a * (1 / a) = a * (a ^ 2 - 2) := by rw [h_eq1]
    rw [mul_one_div_cancel ha_ne] at hmul
    have hexp : a * (a ^ 2 - 2) = a ^ 3 - 2 * a := by ring
    rw [hexp] at hmul
    linarith
  have hfact : (a + 1) * (a ^ 2 - a - 1) = 0 := by
    have hexp : (a + 1) * (a ^ 2 - a - 1) = a ^ 3 - 2 * a - 1 := by ring
    rw [hexp]
    exact h_cube
  have ha2 : a ^ 2 = a + 1 := by
    rcases mul_eq_zero.mp hfact with h | h
    · exfalso
      linarith
    · linarith
  have ha3 : a ^ 3 = 2 * a + 1 := by linear_combination (a + 1) * ha2
  have ha4 : a ^ 4 = 3 * a + 2 := by linear_combination a * ha3 + 2 * ha2
  have ha5 : a ^ 5 = 5 * a + 3 := by linear_combination a * ha4 + 3 * ha2
  have ha6 : a ^ 6 = 8 * a + 5 := by linear_combination a * ha5 + 5 * ha2
  have ha7 : a ^ 7 = 13 * a + 8 := by linear_combination a * ha6 + 8 * ha2
  have ha8 : a ^ 8 = 21 * a + 13 := by linear_combination a * ha7 + 13 * ha2
  have ha9 : a ^ 9 = 34 * a + 21 := by linear_combination a * ha8 + 21 * ha2
  have ha10 : a ^ 10 = 55 * a + 34 := by linear_combination a * ha9 + 34 * ha2
  have ha11 : a ^ 11 = 89 * a + 55 := by linear_combination a * ha10 + 55 * ha2
  have ha12 : a ^ 12 = 144 * a + 89 := by linear_combination a * ha11 + 89 * ha2
  have h_inv : 1 / a = a - 1 := by
    rw [div_eq_iff ha_ne]
    have hmul : (a - 1) * a = 1 := by linear_combination ha2
    exact hmul.symm
  rw [ha12, h_inv]
  ring
