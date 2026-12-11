import Mathlib

open scoped Nat
open scoped Real

/--
If $a$ and $b$ are real numbers, $a^2b^3=\frac{32}{27}$, and $\frac{a}{b^3}=\frac{27}{4}$, what is $a+b$? -/
theorem mathd_algebra_362 (a b : ℝ) (h₀ : a ^ 2 * b ^ 3 = 32 / 27) (h₁ : a / b ^ 3 = 27 / 4) :
    a + b = 8 / 3 := by
  have cube_inj : ∀ x y : ℝ, x ^ 3 = y ^ 3 → x = y := by
    intro x y h
    have hfact : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfact with h1 | h2
    · linarith
    · have hsum : (x + y) ^ 2 + x ^ 2 + y ^ 2 = 0 := by
        linear_combination 2 * h2
      have hx2 : x ^ 2 = 0 := by
        linarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
      have hy2 : y ^ 2 = 0 := by
        linarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
      have hx : x = 0 := by simpa using hx2
      have hy : y = 0 := by simpa using hy2
      rw [hx, hy]
  have hb3_ne : b ^ 3 ≠ 0 := by
    intro hb
    rw [hb, div_zero] at h₁
    norm_num at h₁
  have ha_eq : a = 27 / 4 * b ^ 3 := by
    rw [div_eq_iff hb3_ne] at h₁
    exact h₁
  have hcube : (b ^ 3) ^ 3 = (8 / 27) ^ 3 := by
    rw [ha_eq] at h₀
    linear_combination (16 / 729) * h₀
  have hb3 : b ^ 3 = 8 / 27 := cube_inj _ _ hcube
  have hb_val : b = 2 / 3 := by
    apply cube_inj
    rw [hb3]
    norm_num
  have ha_val : a = 2 := by
    rw [ha_eq, hb3]
    norm_num
  rw [ha_val, hb_val]
  norm_num
