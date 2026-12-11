import Mathlib

open scoped Nat
open scoped Real

/--
Given a nonnegative real number $x,$ let $\langle x\rangle$ denote the fractional part of $x;$ that is, $\langle x\rangle=x-\lfloor x\rfloor,$ where $\lfloor x\rfloor$ denotes the greatest integer less than or equal to $x.$  Suppose that $a$ is positive, $\langle a^{-1}\rangle=\langle a^2\rangle,$ and $2< a^2< 3.$  Find the value of $a^{12}-144a^{-1}.$ -/
theorem aime_1997_p9 (a : ℝ) (h₀ : 0 < a)
    (h₁ : 1 / a - Int.floor (1 / a) = a ^ 2 - Int.floor (a ^ 2)) (h₂ : 2 < a ^ 2) (h₃ : a ^ 2 < 3) :
    a ^ 12 - 144 * (1 / a) = 233 := by
  have ha_ne : a ≠ 0 := ne_of_gt h₀
  have hfloor2 : Int.floor (a ^ 2) = 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have ha_gt1 : 1 < a := by
    by_contra hcon
    push_neg at hcon
    have hle : a ^ 2 ≤ 1 := by
      have hmul := mul_le_mul hcon hcon (le_of_lt h₀) (by norm_num : (0 : ℝ) ≤ 1)
      simpa [pow_two] using hmul
    linarith
  have hfloor_inv : Int.floor (1 / a) = 0 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · exact div_nonneg zero_le_one (le_of_lt h₀)
    · have hlt : 1 / a < 1 := (div_lt_one h₀).mpr ha_gt1
      linarith
  have h_eq1 : 1 / a = a ^ 2 - 2 := by
    rw [hfloor_inv, hfloor2] at h₁
    push_cast at h₁
    linarith
  have h_cubic : a ^ 3 - 2 * a - 1 = 0 := by
    have hmul : (a ^ 2 - 2) * a = 1 := by
      rw [← h_eq1]
      exact one_div_mul_cancel ha_ne
    have hexp : (a ^ 2 - 2) * a = a ^ 3 - 2 * a := by ring
    rw [hexp] at hmul
    linarith
  have hfact : (a + 1) * (a ^ 2 - a - 1) = 0 := by
    have hexp : (a + 1) * (a ^ 2 - a - 1) = a ^ 3 - 2 * a - 1 := by ring
    rw [hexp]
    exact h_cubic
  have hquad : a ^ 2 - a - 1 = 0 := by
    rcases mul_eq_zero.mp hfact with h | h
    · exfalso
      linarith
    · exact h
  have hsq : a ^ 2 = a + 1 := by linarith
  have p3 : a ^ 3 = 2 * a + 1 := by
    calc a ^ 3 = a ^ 2 * a := by ring
      _ = (a + 1) * a := by rw [hsq]
      _ = a ^ 2 + a := by ring
      _ = (a + 1) + a := by rw [hsq]
      _ = 2 * a + 1 := by ring
  have p4 : a ^ 4 = 3 * a + 2 := by
    calc a ^ 4 = a ^ 3 * a := by ring
      _ = (2 * a + 1) * a := by rw [p3]
      _ = 2 * a ^ 2 + a := by ring
      _ = 2 * (a + 1) + a := by rw [hsq]
      _ = 3 * a + 2 := by ring
  have p5 : a ^ 5 = 5 * a + 3 := by
    calc a ^ 5 = a ^ 4 * a := by ring
      _ = (3 * a + 2) * a := by rw [p4]
      _ = 3 * a ^ 2 + 2 * a := by ring
      _ = 3 * (a + 1) + 2 * a := by rw [hsq]
      _ = 5 * a + 3 := by ring
  have p6 : a ^ 6 = 8 * a + 5 := by
    calc a ^ 6 = a ^ 5 * a := by ring
      _ = (5 * a + 3) * a := by rw [p5]
      _ = 5 * a ^ 2 + 3 * a := by ring
      _ = 5 * (a + 1) + 3 * a := by rw [hsq]
      _ = 8 * a + 5 := by ring
  have p7 : a ^ 7 = 13 * a + 8 := by
    calc a ^ 7 = a ^ 6 * a := by ring
      _ = (8 * a + 5) * a := by rw [p6]
      _ = 8 * a ^ 2 + 5 * a := by ring
      _ = 8 * (a + 1) + 5 * a := by rw [hsq]
      _ = 13 * a + 8 := by ring
  have p8 : a ^ 8 = 21 * a + 13 := by
    calc a ^ 8 = a ^ 7 * a := by ring
      _ = (13 * a + 8) * a := by rw [p7]
      _ = 13 * a ^ 2 + 8 * a := by ring
      _ = 13 * (a + 1) + 8 * a := by rw [hsq]
      _ = 21 * a + 13 := by ring
  have p9 : a ^ 9 = 34 * a + 21 := by
    calc a ^ 9 = a ^ 8 * a := by ring
      _ = (21 * a + 13) * a := by rw [p8]
      _ = 21 * a ^ 2 + 13 * a := by ring
      _ = 21 * (a + 1) + 13 * a := by rw [hsq]
      _ = 34 * a + 21 := by ring
  have p10 : a ^ 10 = 55 * a + 34 := by
    calc a ^ 10 = a ^ 9 * a := by ring
      _ = (34 * a + 21) * a := by rw [p9]
      _ = 34 * a ^ 2 + 21 * a := by ring
      _ = 34 * (a + 1) + 21 * a := by rw [hsq]
      _ = 55 * a + 34 := by ring
  have p11 : a ^ 11 = 89 * a + 55 := by
    calc a ^ 11 = a ^ 10 * a := by ring
      _ = (55 * a + 34) * a := by rw [p10]
      _ = 55 * a ^ 2 + 34 * a := by ring
      _ = 55 * (a + 1) + 34 * a := by rw [hsq]
      _ = 89 * a + 55 := by ring
  have p12 : a ^ 12 = 144 * a + 89 := by
    calc a ^ 12 = a ^ 11 * a := by ring
      _ = (89 * a + 55) * a := by rw [p11]
      _ = 89 * a ^ 2 + 55 * a := by ring
      _ = 89 * (a + 1) + 55 * a := by rw [hsq]
      _ = 144 * a + 89 := by ring
  have h_inv : 1 / a = a - 1 := by
    field_simp
    ring_nf
    ring_nf at hquad
    linarith
  calc a ^ 12 - 144 * (1 / a) = (144 * a + 89) - 144 * (1 / a) := by rw [p12]
    _ = 233 := by rw [h_inv]; ring
