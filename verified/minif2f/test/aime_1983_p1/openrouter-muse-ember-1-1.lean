import Mathlib

open scoped Nat
open scoped Real

/--
Let $x$, $y$, and $z$ all exceed 1 and let $w$ be a positive number such that \[\log_x w = 24,\quad \log_y w = 40 \quad\text{and}\quad \log_{xyz} w = 12.\]  Find $\log_z w$. -/
theorem aime_1983_p1 (x y z w : ℕ) (ht : 1 < x ∧ 1 < y ∧ 1 < z) (hw : 0 ≤ w)
    (h0 : Real.log w / Real.log x = 24) (h1 : Real.log w / Real.log y = 40)
    (h2 : Real.log w / Real.log (x * y * z) = 12) : Real.log w / Real.log z = 60 := by
  obtain ⟨hx, hy, hz⟩ := ht
  have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hyR : (1 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hzR : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hxR
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos hyR
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos hzR
  have hx0 : (x : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hy0 : (y : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hz0 : (z : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hlogxyz : Real.log ((x : ℝ) * (y : ℝ) * (z : ℝ))
      = Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ) := by
    rw [Real.log_mul (mul_ne_zero hx0 hy0) hz0, Real.log_mul hx0 hy0]
  rw [hlogxyz] at h2
  have h0' : Real.log (w : ℝ) = 24 * Real.log (x : ℝ) :=
    (div_eq_iff hlogx.ne').mp h0
  have h1' : Real.log (w : ℝ) = 40 * Real.log (y : ℝ) :=
    (div_eq_iff hlogy.ne').mp h1
  have hsum_ne : Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ) ≠ 0 :=
    ne_of_gt (by linarith)
  have h2' : Real.log (w : ℝ)
      = 12 * (Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ)) :=
    (div_eq_iff hsum_ne).mp h2
  have hfinal : Real.log (w : ℝ) = 60 * Real.log (z : ℝ) := by
    linarith [h0', h1', h2']
  exact (div_eq_iff hlogz.ne').mpr hfinal
