import Mathlib

open scoped Nat
open scoped Real

/--
Let $f$ be a real-valued function defined for all real numbers, such that for some $a>0$ we have \[ f(x+a)={1\over2}+\sqrt{f(x)-f(x)^2} \] for all $x$.
Prove that $f$ is periodic, and give an example of such a non-constant $f$ for $a=1$. -/
theorem imo_1968_p5_1 (a : ℝ) (f : ℝ → ℝ) (h₀ : 0 < a)
    (h₁ : ∀ x, f (x + a) = 1 / 2 + Real.sqrt (f x - f x ^ 2)) : ∃ b > 0, ∀ x, f (x + b) = f x := by
  have hge : ∀ x, 1 / 2 ≤ f x := by
    intro x
    have h := h₁ (x - a)
    have hx : x - a + a = x := by ring
    rw [hx] at h
    rw [h]
    have hnn := Real.sqrt_nonneg (f (x - a) - f (x - a) ^ 2)
    linarith
  have hle : ∀ x, f x ≤ 1 := by
    intro x
    have h := h₁ (x - a)
    have hx : x - a + a = x := by ring
    rw [hx] at h
    rw [h]
    have hbound : f (x - a) - f (x - a) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (f (x - a) - 1 / 2)]
    have hsqrt : Real.sqrt (f (x - a) - f (x - a) ^ 2) ≤ 1 / 2 := by
      have h1 : Real.sqrt (f (x - a) - f (x - a) ^ 2) ≤ Real.sqrt (1 / 4) :=
        Real.sqrt_le_sqrt hbound
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2] at h1
      exact h1
    linarith
  refine ⟨2 * a, by linarith, ?_⟩
  intro x
  have ht_low := hge x
  have ht_high := hle x
  have h_nonneg : 0 ≤ f x - f x ^ 2 := by
    have hprod : 0 ≤ f x * (1 - f x) := mul_nonneg (by linarith) (by linarith)
    have heq : f x * (1 - f x) = f x - f x ^ 2 := by ring
    linarith
  have h1x := h₁ x
  have h1xa := h₁ (x + a)
  have hx2 : x + 2 * a = x + a + a := by ring
  rw [hx2, h1xa, h1x]
  set s := Real.sqrt (f x - f x ^ 2) with hs
  have hs_sq : s ^ 2 = f x - f x ^ 2 := Real.sq_sqrt h_nonneg
  have hcalc : (1 / 2 + s) - (1 / 2 + s) ^ 2 = 1 / 4 - s ^ 2 := by ring
  rw [hcalc, hs_sq]
  have heq2 : (1 / 4 : ℝ) - (f x - f x ^ 2) = (f x - 1 / 2) ^ 2 := by ring
  rw [heq2, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ f x - 1 / 2)]
  linarith
