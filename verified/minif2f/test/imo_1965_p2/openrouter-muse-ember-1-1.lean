import Mathlib

open scoped Nat
open scoped Real

/-- Consider the sytem of equations
 \[  a_{11}x_1+a_{12}x_2+a_{13}x_3 = 0 \]\[a_{21}x_1+a_{22}x_2+a_{23}x_3 =0\]\[a_{31}x_1+a_{32}x_2+a_{33}x_3 = 0   \] with unknowns $x_1, x_2, x_3$. The coefficients satisfy the conditions:

a) $a_{11}, a_{22}, a_{33}$ are positive numbers;

b) the remaining coefficients are negative numbers;

c) in each equation, the sum ofthe coefficients is positive.

Prove that the given system has only the solution $x_1=x_2=x_3=0$. -/
theorem imo_1965_p2 (x y z : ℝ) (a : ℕ → ℝ) (h₀ : 0 < a 0 ∧ 0 < a 4 ∧ 0 < a 8)
    (h₁ : a 1 < 0 ∧ a 2 < 0) (h₂ : a 3 < 0 ∧ a 5 < 0) (h₃ : a 6 < 0 ∧ a 7 < 0)
    (h₄ : 0 < a 0 + a 1 + a 2) (h₅ : 0 < a 3 + a 4 + a 5) (h₆ : 0 < a 6 + a 7 + a 8)
    (h₇ : a 0 * x + a 1 * y + a 2 * z = 0) (h₈ : a 3 * x + a 4 * y + a 5 * z = 0)
    (h₉ : a 6 * x + a 7 * y + a 8 * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have keyx : |y| ≤ |x| → |z| ≤ |x| → x = 0 := by
    intro hy hz
    by_contra hxne
    have hxpos : 0 < |x| := abs_pos.mpr hxne
    have ha0 : 0 < a 0 := h₀.1
    have ha1 : a 1 < 0 := h₁.1
    have ha2 : a 2 < 0 := h₁.2
    have hsum : -a 1 + -a 2 < a 0 := by linarith [h₄]
    have h1 : a 0 * |x| ≤ (-a 1) * |y| + (-a 2) * |z| := by
      have h_eq_abs : |a 0 * x| = a 0 * |x| := by rw [abs_mul, abs_of_pos ha0]
      have h_le : |a 0 * x| ≤ |a 1 * y| + |a 2 * z| := by
        have heq2 : a 0 * x = -(a 1 * y) - (a 2 * z) := by linarith [h₇]
        rw [heq2]
        calc |-(a 1 * y) - (a 2 * z)| ≤ |-(a 1 * y)| + |a 2 * z| := abs_sub _ _
          _ = |a 1 * y| + |a 2 * z| := by rw [abs_neg]
      rw [h_eq_abs] at h_le
      have e1 : |a 1 * y| = (-a 1) * |y| := by rw [abs_mul, abs_of_neg ha1]
      have e2 : |a 2 * z| = (-a 2) * |z| := by rw [abs_mul, abs_of_neg ha2]
      rw [e1, e2] at h_le
      exact h_le
    have h2 : (-a 1) * |y| + (-a 2) * |z| ≤ (-a 1) * |x| + (-a 2) * |x| := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left hy (by linarith)
      · apply mul_le_mul_of_nonneg_left hz (by linarith)
    have h3 : (-a 1) * |x| + (-a 2) * |x| < a 0 * |x| := by
      have heq3 : (-a 1) * |x| + (-a 2) * |x| = ((-a 1) + (-a 2)) * |x| := by ring
      rw [heq3]
      exact mul_lt_mul_of_pos_right hsum hxpos
    linarith [h1, h2, h3]
  have keyy : |x| ≤ |y| → |z| ≤ |y| → y = 0 := by
    intro hx hz
    by_contra hyne
    have hypos : 0 < |y| := abs_pos.mpr hyne
    have ha4 : 0 < a 4 := h₀.2.1
    have ha3 : a 3 < 0 := h₂.1
    have ha5 : a 5 < 0 := h₂.2
    have hsum : -a 3 + -a 5 < a 4 := by linarith [h₅]
    have h1 : a 4 * |y| ≤ (-a 3) * |x| + (-a 5) * |z| := by
      have h_eq_abs : |a 4 * y| = a 4 * |y| := by rw [abs_mul, abs_of_pos ha4]
      have h_le : |a 4 * y| ≤ |a 3 * x| + |a 5 * z| := by
        have heq2 : a 4 * y = -(a 3 * x) - (a 5 * z) := by linarith [h₈]
        rw [heq2]
        calc |-(a 3 * x) - (a 5 * z)| ≤ |-(a 3 * x)| + |a 5 * z| := abs_sub _ _
          _ = |a 3 * x| + |a 5 * z| := by rw [abs_neg]
      rw [h_eq_abs] at h_le
      have e1 : |a 3 * x| = (-a 3) * |x| := by rw [abs_mul, abs_of_neg ha3]
      have e2 : |a 5 * z| = (-a 5) * |z| := by rw [abs_mul, abs_of_neg ha5]
      rw [e1, e2] at h_le
      exact h_le
    have h2 : (-a 3) * |x| + (-a 5) * |z| ≤ (-a 3) * |y| + (-a 5) * |y| := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left hx (by linarith)
      · apply mul_le_mul_of_nonneg_left hz (by linarith)
    have h3 : (-a 3) * |y| + (-a 5) * |y| < a 4 * |y| := by
      have heq3 : (-a 3) * |y| + (-a 5) * |y| = ((-a 3) + (-a 5)) * |y| := by ring
      rw [heq3]
      exact mul_lt_mul_of_pos_right hsum hypos
    linarith [h1, h2, h3]
  have keyz : |x| ≤ |z| → |y| ≤ |z| → z = 0 := by
    intro hx hy
    by_contra hzne
    have hzpos : 0 < |z| := abs_pos.mpr hzne
    have ha8 : 0 < a 8 := h₀.2.2
    have ha6 : a 6 < 0 := h₃.1
    have ha7 : a 7 < 0 := h₃.2
    have hsum : -a 6 + -a 7 < a 8 := by linarith [h₆]
    have h1 : a 8 * |z| ≤ (-a 6) * |x| + (-a 7) * |y| := by
      have h_eq_abs : |a 8 * z| = a 8 * |z| := by rw [abs_mul, abs_of_pos ha8]
      have h_le : |a 8 * z| ≤ |a 6 * x| + |a 7 * y| := by
        have heq2 : a 8 * z = -(a 6 * x) - (a 7 * y) := by linarith [h₉]
        rw [heq2]
        calc |-(a 6 * x) - (a 7 * y)| ≤ |-(a 6 * x)| + |a 7 * y| := abs_sub _ _
          _ = |a 6 * x| + |a 7 * y| := by rw [abs_neg]
      rw [h_eq_abs] at h_le
      have e1 : |a 6 * x| = (-a 6) * |x| := by rw [abs_mul, abs_of_neg ha6]
      have e2 : |a 7 * y| = (-a 7) * |y| := by rw [abs_mul, abs_of_neg ha7]
      rw [e1, e2] at h_le
      exact h_le
    have h2 : (-a 6) * |x| + (-a 7) * |y| ≤ (-a 6) * |z| + (-a 7) * |z| := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left hx (by linarith)
      · apply mul_le_mul_of_nonneg_left hy (by linarith)
    have h3 : (-a 6) * |z| + (-a 7) * |z| < a 8 * |z| := by
      have heq3 : (-a 6) * |z| + (-a 7) * |z| = ((-a 6) + (-a 7)) * |z| := by ring
      rw [heq3]
      exact mul_lt_mul_of_pos_right hsum hzpos
    linarith [h1, h2, h3]
  have hmax : (|y| ≤ |x| ∧ |z| ≤ |x|) ∨ (|x| ≤ |y| ∧ |z| ≤ |y|) ∨ (|x| ≤ |z| ∧ |y| ≤ |z|) := by
    rcases le_total |x| |y| with hxy | hxy
    · rcases le_total |y| |z| with hyz | hyz
      · right; right; exact ⟨le_trans hxy hyz, hyz⟩
      · right; left; exact ⟨hxy, hyz⟩
    · rcases le_total |x| |z| with hxz | hxz
      · right; right; exact ⟨hxz, le_trans hxy hxz⟩
      · left; exact ⟨hxy, hxz⟩
  rcases hmax with ⟨hy, hz⟩ | ⟨hx, hz⟩ | ⟨hx, hy⟩
  · have hx0 : x = 0 := keyx hy hz
    have hy0 : y = 0 := by
      have hle : |y| ≤ 0 := by simpa [hx0] using hy
      have heq : |y| = 0 := le_antisymm hle (abs_nonneg y)
      exact abs_eq_zero.mp heq
    have hz0 : z = 0 := by
      have hle : |z| ≤ 0 := by simpa [hx0] using hz
      have heq : |z| = 0 := le_antisymm hle (abs_nonneg z)
      exact abs_eq_zero.mp heq
    exact ⟨hx0, hy0, hz0⟩
  · have hy0 : y = 0 := keyy hx hz
    have hx0 : x = 0 := by
      have hle : |x| ≤ 0 := by simpa [hy0] using hx
      have heq : |x| = 0 := le_antisymm hle (abs_nonneg x)
      exact abs_eq_zero.mp heq
    have hz0 : z = 0 := by
      have hle : |z| ≤ 0 := by simpa [hy0] using hz
      have heq : |z| = 0 := le_antisymm hle (abs_nonneg z)
      exact abs_eq_zero.mp heq
    exact ⟨hx0, hy0, hz0⟩
  · have hz0 : z = 0 := keyz hx hy
    have hx0 : x = 0 := by
      have hle : |x| ≤ 0 := by simpa [hz0] using hx
      have heq : |x| = 0 := le_antisymm hle (abs_nonneg x)
      exact abs_eq_zero.mp heq
    have hy0 : y = 0 := by
      have hle : |y| ≤ 0 := by simpa [hz0] using hy
      have heq : |y| = 0 := le_antisymm hle (abs_nonneg y)
      exact abs_eq_zero.mp heq
    exact ⟨hx0, hy0, hz0⟩
