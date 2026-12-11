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
  have key1 : |y| ≤ |x| → |z| ≤ |x| → x = 0 := by
    intro hy hz
    have ha0 : 0 < a 0 := h₀.1
    have ha1 : a 1 < 0 := h₁.1
    have ha2 : a 2 < 0 := h₁.2
    have heq : a 0 * x = (-a 1) * y + (-a 2) * z := by linarith [h₇]
    have hle : a 0 * |x| ≤ (-a 1) * |x| + (-a 2) * |x| := by
      calc a 0 * |x| = |a 0 * x| := by rw [abs_mul, abs_of_pos ha0]
        _ = |(-a 1) * y + (-a 2) * z| := by rw [heq]
        _ ≤ |(-a 1) * y| + |(-a 2) * z| := abs_add_le _ _
        _ = (-a 1) * |y| + (-a 2) * |z| := by
            rw [abs_mul, abs_mul]
            have e1 : |-a 1| = -a 1 := abs_of_pos (by linarith)
            have e2 : |-a 2| = -a 2 := abs_of_pos (by linarith)
            rw [e1, e2]
        _ ≤ (-a 1) * |x| + (-a 2) * |x| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hy (by linarith)
            · exact mul_le_mul_of_nonneg_left hz (by linarith)
    have hprod : (a 0 + a 1 + a 2) * |x| ≤ 0 := by
      have he : (a 0 + a 1 + a 2) * |x| = a 0 * |x| + a 1 * |x| + a 2 * |x| := by ring
      rw [he]
      linarith [hle]
    have hxle : |x| ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have hpos := mul_pos h₄ hcon
      linarith
    exact abs_eq_zero.mp (le_antisymm hxle (abs_nonneg x))
  have key2 : |x| ≤ |y| → |z| ≤ |y| → y = 0 := by
    intro hx hz
    have ha4 : 0 < a 4 := h₀.2.1
    have ha3 : a 3 < 0 := h₂.1
    have ha5 : a 5 < 0 := h₂.2
    have heq : a 4 * y = (-a 3) * x + (-a 5) * z := by linarith [h₈]
    have hle : a 4 * |y| ≤ (-a 3) * |y| + (-a 5) * |y| := by
      calc a 4 * |y| = |a 4 * y| := by rw [abs_mul, abs_of_pos ha4]
        _ = |(-a 3) * x + (-a 5) * z| := by rw [heq]
        _ ≤ |(-a 3) * x| + |(-a 5) * z| := abs_add_le _ _
        _ = (-a 3) * |x| + (-a 5) * |z| := by
            rw [abs_mul, abs_mul]
            have e1 : |-a 3| = -a 3 := abs_of_pos (by linarith)
            have e2 : |-a 5| = -a 5 := abs_of_pos (by linarith)
            rw [e1, e2]
        _ ≤ (-a 3) * |y| + (-a 5) * |y| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hx (by linarith)
            · exact mul_le_mul_of_nonneg_left hz (by linarith)
    have hprod : (a 3 + a 4 + a 5) * |y| ≤ 0 := by
      have he : (a 3 + a 4 + a 5) * |y| = a 3 * |y| + a 4 * |y| + a 5 * |y| := by ring
      rw [he]
      linarith [hle]
    have hyle : |y| ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have hpos := mul_pos h₅ hcon
      linarith
    exact abs_eq_zero.mp (le_antisymm hyle (abs_nonneg y))
  have key3 : |x| ≤ |z| → |y| ≤ |z| → z = 0 := by
    intro hx hy
    have ha8 : 0 < a 8 := h₀.2.2
    have ha6 : a 6 < 0 := h₃.1
    have ha7 : a 7 < 0 := h₃.2
    have heq : a 8 * z = (-a 6) * x + (-a 7) * y := by linarith [h₉]
    have hle : a 8 * |z| ≤ (-a 6) * |z| + (-a 7) * |z| := by
      calc a 8 * |z| = |a 8 * z| := by rw [abs_mul, abs_of_pos ha8]
        _ = |(-a 6) * x + (-a 7) * y| := by rw [heq]
        _ ≤ |(-a 6) * x| + |(-a 7) * y| := abs_add_le _ _
        _ = (-a 6) * |x| + (-a 7) * |y| := by
            rw [abs_mul, abs_mul]
            have e1 : |-a 6| = -a 6 := abs_of_pos (by linarith)
            have e2 : |-a 7| = -a 7 := abs_of_pos (by linarith)
            rw [e1, e2]
        _ ≤ (-a 6) * |z| + (-a 7) * |z| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hx (by linarith)
            · exact mul_le_mul_of_nonneg_left hy (by linarith)
    have hprod : (a 6 + a 7 + a 8) * |z| ≤ 0 := by
      have he : (a 6 + a 7 + a 8) * |z| = a 6 * |z| + a 7 * |z| + a 8 * |z| := by ring
      rw [he]
      linarith [hle]
    have hzle : |z| ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have hpos := mul_pos h₆ hcon
      linarith
    exact abs_eq_zero.mp (le_antisymm hzle (abs_nonneg z))
  have hcase : (|y| ≤ |x| ∧ |z| ≤ |x|) ∨ (|x| ≤ |y| ∧ |z| ≤ |y|) ∨
      (|x| ≤ |z| ∧ |y| ≤ |z|) := by
    rcases le_total |x| |y| with h1 | h1 <;>
      rcases le_total |y| |z| with h2 | h2 <;>
      rcases le_total |x| |z| with h3 | h3 <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx0 := key1 h1 h2
    have hax : |x| = 0 := by simp [hx0]
    have hy0 : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg y))
    have hz0 : z = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg z))
    exact ⟨hx0, hy0, hz0⟩
  · have hy0 := key2 h1 h2
    have hay : |y| = 0 := by simp [hy0]
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg x))
    have hz0 : z = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg z))
    exact ⟨hx0, hy0, hz0⟩
  · have hz0 := key3 h1 h2
    have haz : |z| = 0 := by simp [hz0]
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg x))
    have hy0 : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg y))
    exact ⟨hx0, hy0, hz0⟩
