import Mathlib

open scoped Nat
open scoped Real

/--
The function $f$, defined on the set of ordered pairs of positive integers, satisfies the following properties:
\begin{eqnarray*} f(x,x) &=& x, \\ f(x,y) &=& f(y,x), \quad \text{and} \\ (x + y) f(x,y) &=& yf(x,x + y). \end{eqnarray*}
Calculate $f(14,52)$. -/
theorem aime_1988_p8 (f : ℕ → ℕ → ℝ) (h₀ : ∀ x, 0 < x → f x x = x)
    (h₁ : ∀ x y, 0 < x ∧ 0 < y → f x y = f y x)
    (h₂ : ∀ x y, 0 < x ∧ 0 < y → (↑x + ↑y) * f x y = y * f x (x + y)) : f 14 52 = 364 := by
  have e1 : (52 : ℝ) * f 14 38 = 38 * f 14 52 := by
    have h := h₂ 14 38 ⟨by norm_num, by norm_num⟩
    have hnat : (14 + 38 : ℕ) = 52 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e2 : (38 : ℝ) * f 14 24 = 24 * f 14 38 := by
    have h := h₂ 14 24 ⟨by norm_num, by norm_num⟩
    have hnat : (14 + 24 : ℕ) = 38 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e3 : (24 : ℝ) * f 14 10 = 10 * f 14 24 := by
    have h := h₂ 14 10 ⟨by norm_num, by norm_num⟩
    have hnat : (14 + 10 : ℕ) = 24 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e4 : (14 : ℝ) * f 10 4 = 4 * f 10 14 := by
    have h := h₂ 10 4 ⟨by norm_num, by norm_num⟩
    have hnat : (10 + 4 : ℕ) = 14 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e5 : (10 : ℝ) * f 4 6 = 6 * f 4 10 := by
    have h := h₂ 4 6 ⟨by norm_num, by norm_num⟩
    have hnat : (4 + 6 : ℕ) = 10 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e6 : (6 : ℝ) * f 4 2 = 2 * f 4 6 := by
    have h := h₂ 4 2 ⟨by norm_num, by norm_num⟩
    have hnat : (4 + 2 : ℕ) = 6 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have e7 : (4 : ℝ) * f 2 2 = 2 * f 2 4 := by
    have h := h₂ 2 2 ⟨by norm_num, by norm_num⟩
    have hnat : (2 + 2 : ℕ) = 4 := by norm_num
    rw [hnat] at h
    norm_num at h
    linarith
  have h22 : f 2 2 = (2 : ℝ) := by
    have h := h₀ 2 (by norm_num)
    norm_num at h
    linarith
  have s1 : f 14 10 = f 10 14 := h₁ 14 10 ⟨by norm_num, by norm_num⟩
  have s2 : f 4 10 = f 10 4 := h₁ 4 10 ⟨by norm_num, by norm_num⟩
  have s3 : f 4 2 = f 2 4 := h₁ 4 2 ⟨by norm_num, by norm_num⟩
  linarith
