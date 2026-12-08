import Mathlib

open scoped Nat
open scoped Real

/--
Let $x$, $y$, and $z$ all exceed 1 and let $w$ be a positive number such that \[\log_x w = 24,\quad \log_y w = 40 \quad\text{and}\quad \log_{xyz} w = 12.\]  Find $\log_z w$. -/
theorem aime_1983_p1 (x y z w : ℕ) (ht : 1 < x ∧ 1 < y ∧ 1 < z) (hw : 0 ≤ w)
    (h0 : Real.log w / Real.log x = 24) (h1 : Real.log w / Real.log y = 40)
    (h2 : Real.log w / Real.log (x * y * z) = 12) : Real.log w / Real.log z = 60 := by
  obtain ⟨hx, hy, hz⟩ := ht
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hxpos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hypos : 0 < Real.log (y : ℝ) := Real.log_pos hy1
  have hzpos : 0 < Real.log (z : ℝ) := Real.log_pos hz1
  have hxne : (x : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
  have hyne : (y : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hy1)
  have hzne : (z : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz1)
  have hlogxne : Real.log (x : ℝ) ≠ 0 := ne_of_gt hxpos
  have hlogyne : Real.log (y : ℝ) ≠ 0 := ne_of_gt hypos
  have hlogzne : Real.log (z : ℝ) ≠ 0 := ne_of_gt hzpos
  have hw0 : Real.log (w : ℝ) = 24 * Real.log (x : ℝ) := (div_eq_iff hlogxne).mp h0
  have hw1 : Real.log (w : ℝ) = 40 * Real.log (y : ℝ) := (div_eq_iff hlogyne).mp h1
  have hlog : Real.log ((x : ℝ) * (y : ℝ) * (z : ℝ)) =
      Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ) := by
    rw [Real.log_mul (mul_ne_zero hxne hyne) hzne, Real.log_mul hxne hyne]
  have hsumpos : 0 < Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ) :=
    add_pos (add_pos hxpos hypos) hzpos
  have h2' : Real.log (w : ℝ) /
      (Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ)) = 12 := by
    rw [← hlog]
    simpa using h2
  have hw2 : Real.log (w : ℝ) =
      12 * (Real.log (x : ℝ) + Real.log (y : ℝ) + Real.log (z : ℝ)) :=
    (div_eq_iff (ne_of_gt hsumpos)).mp h2'
  have key : Real.log (w : ℝ) = 60 * Real.log (z : ℝ) := by
    linarith [hw0, hw1, hw2]
  exact (div_eq_iff hlogzne).mpr key
