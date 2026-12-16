import Mathlib

open scoped Nat
open scoped Real

/--
Suppose that the roots of the polynomial $P(x)=x^3+ax^2+bx+c$ are $\cos \frac{2\pi}7,\cos \frac{4\pi}7,$ and $\cos \frac{6\pi}7$, where angles are in radians. What is $abc$?

$\textbf{(A) }-\frac{3}{49} \qquad \textbf{(B) }-\frac{1}{28} \qquad \textbf{(C) }\frac{^3\sqrt7}{64} \qquad \textbf{(D) }\frac{1}{32}\qquad \textbf{(E) }\frac{1}{28}$ -/
theorem amc12a_2021_p22 (a b c : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = x ^ 3 + a * x ^ 2 + b * x + c)
    (h₁ :
      f ⁻¹' {0} =
        {Real.cos (2 * Real.pi / 7), Real.cos (4 * Real.pi / 7), Real.cos (6 * Real.pi / 7)}) :
    a * b * c = 1 / 32 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set r1 : ℝ := Real.cos (2 * Real.pi / 7) with hr1
  set r2 : ℝ := Real.cos (4 * Real.pi / 7) with hr2
  set r3 : ℝ := Real.cos (6 * Real.pi / 7) with hr3
  -- Distinctness and values different from 1, by strict antitonicity of cos on [0, π]
  have hlt12 : r2 < r1 := by
    rw [hr1, hr2]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith
    · linarith
    · linarith
  have hlt23 : r3 < r2 := by
    rw [hr2, hr3]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith
    · linarith
    · linarith
  have hlt13 : r3 < r1 := lt_trans hlt23 hlt12
  have hr1_ne : r1 ≠ 1 := by
    have h : r1 < 1 := by
      rw [hr1]
      have h' := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := 2 * Real.pi / 7)
        (by linarith) (by linarith) (by linarith)
      simpa using h'
    exact ne_of_lt h
  have hr2_ne : r2 ≠ 1 := by
    have h : r2 < 1 := by
      rw [hr2]
      have h' := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := 4 * Real.pi / 7)
        (by linarith) (by linarith) (by linarith)
      simpa using h'
    exact ne_of_lt h
  have hr3_ne : r3 ≠ 1 := by
    have h : r3 < 1 := by
      rw [hr3]
      have h' := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (0 : ℝ)) (y := 6 * Real.pi / 7)
        (by linarith) (by linarith) (by linarith)
      simpa using h'
    exact ne_of_lt h
  -- Each ri is a root of f
  have hf1 : f r1 = 0 := by
    have hmem : r1 ∈ f ⁻¹' {0} := by
      rw [h₁]
      simp [hr1]
    exact hmem
  have hf2 : f r2 = 0 := by
    have hmem : r2 ∈ f ⁻¹' {0} := by
      rw [h₁]
      simp [hr2]
    exact hmem
  have hf3 : f r3 = 0 := by
    have hmem : r3 ∈ f ⁻¹' {0} := by
      rw [h₁]
      simp [hr3]
    exact hmem
  have hroot1 : r1 ^ 3 + a * r1 ^ 2 + b * r1 + c = 0 := by
    have := hf1
    rw [h₀] at this
    exact this
  have hroot2 : r2 ^ 3 + a * r2 ^ 2 + b * r2 + c = 0 := by
    have := hf2
    rw [h₀] at this
    exact this
  have hroot3 : r3 ^ 3 + a * r3 ^ 2 + b * r3 + c = 0 := by
    have := hf3
    rw [h₀] at this
    exact this
  -- cos (4x) formula
  have cos4 : ∀ x : ℝ, Real.cos (4 * x) = 8 * (Real.cos x) ^ 4 - 8 * (Real.cos x) ^ 2 + 1 := by
    intro x
    have h : Real.cos (4 * x) = Real.cos (2 * (2 * x)) := by congr 1; ring
    rw [h, Real.cos_two_mul, Real.cos_two_mul]
    ring
  -- For each angle, cos (4θ) = cos (3θ)
  have e1 : Real.cos (4 * (2 * Real.pi / 7)) = Real.cos (3 * (2 * Real.pi / 7)) := by
    have ha : 4 * (2 * Real.pi / 7) = 2 * Real.pi - 6 * Real.pi / 7 := by ring
    have hb : 3 * (2 * Real.pi / 7) = 6 * Real.pi / 7 := by ring
    rw [ha, hb, Real.cos_two_pi_sub]
  have e2 : Real.cos (4 * (4 * Real.pi / 7)) = Real.cos (3 * (4 * Real.pi / 7)) := by
    have ha : 4 * (4 * Real.pi / 7) = 2 * Real.pi / 7 + 2 * Real.pi := by ring
    have hb : 3 * (4 * Real.pi / 7) = 2 * Real.pi - 2 * Real.pi / 7 := by ring
    rw [ha, hb, Real.cos_add_two_pi, Real.cos_two_pi_sub]
  have e3 : Real.cos (4 * (6 * Real.pi / 7)) = Real.cos (3 * (6 * Real.pi / 7)) := by
    have ha : 4 * (6 * Real.pi / 7) = (2 * Real.pi - 4 * Real.pi / 7) + 2 * Real.pi := by ring
    have hb : 3 * (6 * Real.pi / 7) = 4 * Real.pi / 7 + 2 * Real.pi := by ring
    rw [ha, hb, Real.cos_add_two_pi, Real.cos_two_pi_sub, Real.cos_add_two_pi]
  -- Key algebraic step: from cos4 = cos3 get the cubic
  have key : ∀ y : ℝ, 8 * y ^ 4 - 8 * y ^ 2 + 1 = 4 * y ^ 3 - 3 * y → y ≠ 1 →
      y ^ 3 + (1 / 2) * y ^ 2 - (1 / 2) * y - 1 / 8 = 0 := by
    intro y hy hy1
    have hfact : (y - 1) * (8 * y ^ 3 + 4 * y ^ 2 - 4 * y - 1) = 0 := by
      linear_combination hy
    rcases mul_eq_zero.mp hfact with h | h
    · exfalso
      apply hy1
      linarith
    · linarith
  have hcub1 : r1 ^ 3 + (1 / 2) * r1 ^ 2 - (1 / 2) * r1 - 1 / 8 = 0 := by
    apply key r1 _ hr1_ne
    have h := e1
    rw [cos4, Real.cos_three_mul] at h
    exact h
  have hcub2 : r2 ^ 3 + (1 / 2) * r2 ^ 2 - (1 / 2) * r2 - 1 / 8 = 0 := by
    apply key r2 _ hr2_ne
    have h := e2
    rw [cos4, Real.cos_three_mul] at h
    exact h
  have hcub3 : r3 ^ 3 + (1 / 2) * r3 ^ 2 - (1 / 2) * r3 - 1 / 8 = 0 := by
    apply key r3 _ hr3_ne
    have h := e3
    rw [cos4, Real.cos_three_mul] at h
    exact h
  -- Subtracting, each ri satisfies the same quadratic
  have eq1 : (a - 1 / 2) * r1 ^ 2 + (b + 1 / 2) * r1 + (c + 1 / 8) = 0 := by
    linarith [hroot1, hcub1]
  have eq2 : (a - 1 / 2) * r2 ^ 2 + (b + 1 / 2) * r2 + (c + 1 / 8) = 0 := by
    linarith [hroot2, hcub2]
  have eq3 : (a - 1 / 2) * r3 ^ 2 + (b + 1 / 2) * r3 + (c + 1 / 8) = 0 := by
    linarith [hroot3, hcub3]
  -- A quadratic with three distinct roots has all coefficients zero
  have h12 : (a - 1 / 2) * (r1 + r2) + (b + 1 / 2) = 0 := by
    have hprod : ((a - 1 / 2) * (r1 + r2) + (b + 1 / 2)) * (r1 - r2) = 0 := by
      linear_combination eq1 - eq2
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exfalso
      have : r1 = r2 := by linarith
      linarith [hlt12]
  have h13 : (a - 1 / 2) * (r1 + r3) + (b + 1 / 2) = 0 := by
    have hprod : ((a - 1 / 2) * (r1 + r3) + (b + 1 / 2)) * (r1 - r3) = 0 := by
      linear_combination eq1 - eq3
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exfalso
      have : r1 = r3 := by linarith
      linarith [hlt13]
  have ha0 : a - 1 / 2 = 0 := by
    have hprod : (a - 1 / 2) * (r2 - r3) = 0 := by
      linear_combination h12 - h13
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exfalso
      have : r2 = r3 := by linarith
      linarith [hlt23]
  have hb0 : b + 1 / 2 = 0 := by
    rw [ha0] at h12
    simpa using h12
  have hc0 : c + 1 / 8 = 0 := by
    rw [ha0, hb0] at eq1
    simpa using eq1
  have ha : a = 1 / 2 := by linarith
  have hb : b = -1 / 2 := by linarith
  have hc : c = -1 / 8 := by linarith
  rw [ha, hb, hc]
  norm_num
