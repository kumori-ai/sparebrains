import Mathlib

open scoped Nat
open scoped Real

theorem algebra_abpbcpcageq3_sumaonsqrtapbgeq3onsqrt2 (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
    (h₁ : 3 ≤ a * b + b * c + c * a) :
    3 / Real.sqrt 2 ≤ a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) := by
  obtain ⟨ha, hb, hc⟩ := h₀
  have hs1 : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (b + c) := Real.sqrt_pos.mpr (by linarith)
  have hs3 : 0 < Real.sqrt (c + a) := Real.sqrt_pos.mpr (by linarith)
  have hs1ne : Real.sqrt (a + b) ≠ 0 := ne_of_gt hs1
  have hs2ne : Real.sqrt (b + c) ≠ 0 := ne_of_gt hs2
  have hs3ne : Real.sqrt (c + a) ≠ 0 := ne_of_gt hs3
  have cauchy3 : ∀ x1 x2 x3 y1 y2 y3 : ℝ,
      (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
        (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    intro x1 x2 x3 y1 y2 y3
    have hid : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2)
        - (x1 * y1 + x2 * y2 + x3 * y3) ^ 2
        = (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2
          + (x2 * y3 - x3 * y2) ^ 2 := by ring
    have hnn : 0 ≤ (x1 * y2 - x2 * y1) ^ 2 + (x1 * y3 - x3 * y1) ^ 2
        + (x2 * y3 - x3 * y2) ^ 2 := by positivity
    linarith
  have hxy1 : Real.sqrt (a / Real.sqrt (a + b)) * Real.sqrt (a * Real.sqrt (a + b)) = a := by
    rw [← Real.sqrt_mul (div_nonneg ha.le hs1.le)]
    have heq : a / Real.sqrt (a + b) * (a * Real.sqrt (a + b)) = a ^ 2 := by
      field_simp
    rw [heq, Real.sqrt_sq ha.le]
  have hxy2 : Real.sqrt (b / Real.sqrt (b + c)) * Real.sqrt (b * Real.sqrt (b + c)) = b := by
    rw [← Real.sqrt_mul (div_nonneg hb.le hs2.le)]
    have heq : b / Real.sqrt (b + c) * (b * Real.sqrt (b + c)) = b ^ 2 := by
      field_simp
    rw [heq, Real.sqrt_sq hb.le]
  have hxy3 : Real.sqrt (c / Real.sqrt (c + a)) * Real.sqrt (c * Real.sqrt (c + a)) = c := by
    rw [← Real.sqrt_mul (div_nonneg hc.le hs3.le)]
    have heq : c / Real.sqrt (c + a) * (c * Real.sqrt (c + a)) = c ^ 2 := by
      field_simp
    rw [heq, Real.sqrt_sq hc.le]
  have hx1 : (Real.sqrt (a / Real.sqrt (a + b))) ^ 2 = a / Real.sqrt (a + b) :=
    Real.sq_sqrt (div_nonneg ha.le hs1.le)
  have hx2 : (Real.sqrt (b / Real.sqrt (b + c))) ^ 2 = b / Real.sqrt (b + c) :=
    Real.sq_sqrt (div_nonneg hb.le hs2.le)
  have hx3 : (Real.sqrt (c / Real.sqrt (c + a))) ^ 2 = c / Real.sqrt (c + a) :=
    Real.sq_sqrt (div_nonneg hc.le hs3.le)
  have hy1 : (Real.sqrt (a * Real.sqrt (a + b))) ^ 2 = a * Real.sqrt (a + b) :=
    Real.sq_sqrt (mul_nonneg ha.le hs1.le)
  have hy2 : (Real.sqrt (b * Real.sqrt (b + c))) ^ 2 = b * Real.sqrt (b + c) :=
    Real.sq_sqrt (mul_nonneg hb.le hs2.le)
  have hy3 : (Real.sqrt (c * Real.sqrt (c + a))) ^ 2 = c * Real.sqrt (c + a) :=
    Real.sq_sqrt (mul_nonneg hc.le hs3.le)
  have hC1 := cauchy3 (Real.sqrt (a / Real.sqrt (a + b))) (Real.sqrt (b / Real.sqrt (b + c)))
    (Real.sqrt (c / Real.sqrt (c + a))) (Real.sqrt (a * Real.sqrt (a + b)))
    (Real.sqrt (b * Real.sqrt (b + c))) (Real.sqrt (c * Real.sqrt (c + a)))
  rw [hxy1, hxy2, hxy3, hx1, hx2, hx3, hy1, hy2, hy3] at hC1
  have hxy1' : Real.sqrt a * Real.sqrt (a * (a + b)) = a * Real.sqrt (a + b) := by
    rw [← Real.sqrt_mul ha.le]
    have heq : a * (a * (a + b)) = a ^ 2 * (a + b) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hxy2' : Real.sqrt b * Real.sqrt (b * (b + c)) = b * Real.sqrt (b + c) := by
    rw [← Real.sqrt_mul hb.le]
    have heq : b * (b * (b + c)) = b ^ 2 * (b + c) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hxy3' : Real.sqrt c * Real.sqrt (c * (c + a)) = c * Real.sqrt (c + a) := by
    rw [← Real.sqrt_mul hc.le]
    have heq : c * (c * (c + a)) = c ^ 2 * (c + a) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hx1' : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hx2' : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
  have hx3' : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  have hy1' : (Real.sqrt (a * (a + b))) ^ 2 = a * (a + b) :=
    Real.sq_sqrt (mul_nonneg ha.le (by linarith))
  have hy2' : (Real.sqrt (b * (b + c))) ^ 2 = b * (b + c) :=
    Real.sq_sqrt (mul_nonneg hb.le (by linarith))
  have hy3' : (Real.sqrt (c * (c + a))) ^ 2 = c * (c + a) :=
    Real.sq_sqrt (mul_nonneg hc.le (by linarith))
  have hC2 := cauchy3 (Real.sqrt a) (Real.sqrt b) (Real.sqrt c)
    (Real.sqrt (a * (a + b))) (Real.sqrt (b * (b + c))) (Real.sqrt (c * (c + a)))
  rw [hxy1', hxy2', hxy3', hx1', hx2', hx3', hy1', hy2', hy3'] at hC2
  have hppos : 0 < a + b + c := by linarith
  have hTpos : 0 < a * (a + b) + b * (b + c) + c * (c + a) := by
    have h1 : 0 < a * (a + b) := mul_pos ha (by linarith)
    have h2 : 0 < b * (b + c) := mul_pos hb (by linarith)
    have h3 : 0 < c * (c + a) := mul_pos hc (by linarith)
    linarith
  have hSnonneg : 0 ≤ a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) := by
    apply add_nonneg
    · apply add_nonneg
      · exact div_nonneg ha.le hs1.le
      · exact div_nonneg hb.le hs2.le
    · exact div_nonneg hc.le hs3.le
  have hUnonneg : 0 ≤ a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a) := by
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg ha.le hs1.le
      · exact mul_nonneg hb.le hs2.le
    · exact mul_nonneg hc.le hs3.le
  have h9T : 9 * (a * (a + b) + b * (b + c) + c * (c + a)) ≤ 2 * (a + b + c) ^ 3 := by
    have hident : 2 * (a + b + c) ^ 3
        - 9 * (a * (a + b) + b * (b + c) + c * (c + a))
        = ((a + b + c) - 3) ^ 2 * (2 * (a + b + c) + 3)
          + 9 * ((a * b + b * c + c * a) - 3) := by ring
    have hnn : 0 ≤ ((a + b + c) - 3) ^ 2 * (2 * (a + b + c) + 3)
        + 9 * ((a * b + b * c + c * a) - 3) := by
      apply add_nonneg
      · exact mul_nonneg (sq_nonneg _) (by linarith)
      · linarith
    linarith
  have combine : ∀ p S U T : ℝ, 0 < p → 0 < T → 0 ≤ S → 0 ≤ U →
      p ^ 2 ≤ S * U → U ^ 2 ≤ p * T → 9 * T ≤ 2 * p ^ 3 → 9 / 2 ≤ S ^ 2 := by
    intro p S U T hp hT hS hU h1 h2 h9
    have step_a : p ^ 2 * p ^ 2 ≤ (S * U) * (S * U) :=
      mul_le_mul h1 h1 (sq_nonneg p) (mul_nonneg hS hU)
    have step_b : S ^ 2 * U ^ 2 ≤ S ^ 2 * (p * T) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg S)
    have step_c : p ^ 3 * p ≤ (S ^ 2 * T) * p := by
      calc p ^ 3 * p = p ^ 2 * p ^ 2 := by ring
        _ ≤ (S * U) * (S * U) := step_a
        _ = S ^ 2 * U ^ 2 := by ring
        _ ≤ S ^ 2 * (p * T) := step_b
        _ = (S ^ 2 * T) * p := by ring
    have hp3 : p ^ 3 ≤ S ^ 2 * T := by
      by_contra h
      rw [not_le] at h
      have hlt := mul_lt_mul_of_pos_right h hp
      linarith
    have step_d : 9 * T ≤ (2 * S ^ 2) * T := by
      calc 9 * T ≤ 2 * p ^ 3 := h9
        _ ≤ 2 * (S ^ 2 * T) := by linarith
        _ = (2 * S ^ 2) * T := by ring
    have h92 : 9 ≤ 2 * S ^ 2 := by
      by_contra h
      rw [not_le] at h
      have hlt := mul_lt_mul_of_pos_right h hT
      linarith
    linarith
  set S := a / Real.sqrt (a + b) + b / Real.sqrt (b + c) + c / Real.sqrt (c + a) with hSdef
  set U := a * Real.sqrt (a + b) + b * Real.sqrt (b + c) + c * Real.sqrt (c + a) with hUdef
  set T := a * (a + b) + b * (b + c) + c * (c + a) with hTdef
  set p := a + b + c with hpdef
  have hS2 : (9 : ℝ) / 2 ≤ S ^ 2 :=
    combine p S U T hppos hTpos hSnonneg hUnonneg hC1 hC2 h9T
  have htpos : 0 < 3 / Real.sqrt 2 :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have htarget_sq : (3 / Real.sqrt 2) ^ 2 ≤ S ^ 2 := by
    have heq : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [heq]
    exact hS2
  by_contra hcon
  rw [not_le] at hcon
  have hprod : 0 < (3 / Real.sqrt 2 - S) * (3 / Real.sqrt 2 + S) :=
    mul_pos (sub_pos.mpr hcon) (by linarith)
  have hid2 : (3 / Real.sqrt 2 - S) * (3 / Real.sqrt 2 + S)
      = (3 / Real.sqrt 2) ^ 2 - S ^ 2 := by ring
  linarith
