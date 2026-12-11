import Mathlib

open scoped Nat
open scoped Real

/--
Let $f$ be a real-valued function defined for all real numbers, such that for some $a>0$ we have \[ f(x+a)={1\over2}+\sqrt{f(x)-f(x)^2} \] for all $x$.
Prove that $f$ is periodic, and give an example of such a non-constant $f$ for $a=1$. -/
theorem imo_1968_p5_1 (a : ℝ) (f : ℝ → ℝ) (h₀ : 0 < a)
    (h₁ : ∀ x, f (x + a) = 1 / 2 + Real.sqrt (f x - f x ^ 2)) : ∃ b > 0, ∀ x, f (x + b) = f x := by
  have hge : ∀ y, 1 / 2 ≤ f y := by
    intro y
    have h := h₁ (y - a)
    have hy : y - a + a = y := by ring
    rw [hy] at h
    have hsqrt : 0 ≤ Real.sqrt (f (y - a) - f (y - a) ^ 2) := Real.sqrt_nonneg _
    linarith
  have hle : ∀ y, f y ≤ 1 := by
    intro y
    have h := h₁ (y - a)
    have hy : y - a + a = y := by ring
    rw [hy] at h
    have hle1 : f (y - a) - f (y - a) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (f (y - a) - 1 / 2)]
    have hsqrt_le : Real.sqrt (f (y - a) - f (y - a) ^ 2) ≤ 1 / 2 := by
      have hmono := Real.sqrt_le_sqrt hle1
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rwa [h14] at hmono
    linarith
  refine ⟨2 * a, by linarith, ?_⟩
  intro x
  have ht1 := hge x
  have ht2 := hle x
  have hnn : 0 ≤ f x - f x ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ f x by linarith)
      (show (0 : ℝ) ≤ 1 - f x by linarith)]
  have hu2 : (Real.sqrt (f x - f x ^ 2)) ^ 2 = f x - f x ^ 2 := Real.sq_sqrt hnn
  have hss : f (x + a) - f (x + a) ^ 2 = (f x - 1 / 2) ^ 2 := by
    rw [h₁ x]
    linear_combination -hu2
  have hsqrt2 : Real.sqrt (f (x + a) - f (x + a) ^ 2) = f x - 1 / 2 := by
    rw [hss]
    exact Real.sqrt_sq (by linarith)
  have h2 := h₁ (x + a)
  have hx2 : x + a + a = x + 2 * a := by ring
  rw [hx2, hsqrt2] at h2
  linarith
