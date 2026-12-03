import Mathlib

open scoped Nat
open scoped Real

theorem algebra_amgm_sumasqdivbgeqsuma (a b c d : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) :
    a ^ 2 / b + b ^ 2 / c + c ^ 2 / d + d ^ 2 / a ≥ a + b + c + d := by
  have ha : 0 < a := h₀.1
  have hb : 0 < b := h₀.2.1
  have hc : 0 < c := h₀.2.2.1
  have hd : 0 < d := h₀.2.2.2
  have h1 : a^2 / b + b ≥ 2 * a := by
    have : a^2 / b + b - 2 * a = (a - b)^2 / b := by
      field_simp [hb.ne']
      ring
    have : (a - b)^2 / b ≥ 0 := by
      apply div_nonneg
      nlinarith
      linarith
    linarith
  have h2 : b^2 / c + c ≥ 2 * b := by
    have : b^2 / c + c - 2 * b = (b - c)^2 / c := by
      field_simp [hc.ne']
      ring
    have : (b - c)^2 / c ≥ 0 := by
      apply div_nonneg
      nlinarith
      linarith
    linarith
  have h3 : c^2 / d + d ≥ 2 * c := by
    have : c^2 / d + d - 2 * c = (c - d)^2 / d := by
      field_simp [hd.ne']
      ring
    have : (c - d)^2 / d ≥ 0 := by
      apply div_nonneg
      nlinarith
      linarith
    linarith
  have h4 : d^2 / a + a ≥ 2 * d := by
    have : d^2 / a + a - 2 * d = (d - a)^2 / a := by
      field_simp [ha.ne']
      ring
    have : (d - a)^2 / a ≥ 0 := by
      apply div_nonneg
      nlinarith
      linarith
    linarith
  linarith
