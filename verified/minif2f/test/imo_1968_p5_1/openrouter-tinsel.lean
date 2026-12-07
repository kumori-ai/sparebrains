import Mathlib

open scoped Nat
open scoped Real

/--
Let $f$ be a real-valued function defined for all real numbers, such that for some $a>0$ we have \[ f(x+a)={1\over2}+\sqrt{f(x)-f(x)^2} \] for all $x$.
Prove that $f$ is periodic, and give an example of such a non-constant $f$ for $a=1$. -/
theorem imo_1968_p5_1 (a : ℝ) (f : ℝ → ℝ) (h₀ : 0 < a)
    (h₁ : ∀ x, f (x + a) = 1 / 2 + Real.sqrt (f x - f x ^ 2)) : ∃ b > 0, ∀ x, f (x + b) = f x := by
  have h_rep : ∀ t : ℝ, f t = 1 / 2 + Real.sqrt (f (t - a) - f (t - a) ^ 2) := by
    intro t
    have h := h₁ (t - a)
    rwa [sub_add_cancel] at h
  have h_lower : ∀ t : ℝ, 1 / 2 ≤ f t := by
    intro t
    rw [h_rep t]
    have hs : 0 ≤ Real.sqrt (f (t - a) - f (t - a) ^ 2) := Real.sqrt_nonneg _
    linarith
  have h_upper : ∀ t : ℝ, f t ≤ 1 := by
    intro t
    rw [h_rep t]
    have hle : f (t - a) - f (t - a) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (f (t - a) - 1 / 2)]
    have hsqrt : Real.sqrt (f (t - a) - f (t - a) ^ 2) ≤ 1 / 2 := by
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        have h14eq : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        rw [h14eq]
        exact Real.sqrt_sq (by norm_num)
      rw [← h14]
      gcongr <;> exact hle
    linarith
  refine ⟨2 * a, by linarith, ?_⟩
  intro x
  have hx_lower : 1 / 2 ≤ f x := h_lower x
  have hx_upper : f x ≤ 1 := h_upper x
  have h_nonneg : 0 ≤ f x - f x ^ 2 := by
    have hprod : 0 ≤ f x * (1 - f x) := mul_nonneg (by linarith) (by linarith)
    have heq : f x - f x ^ 2 = f x * (1 - f x) := by ring
    rw [heq]
    exact hprod
  have h_mid : f (x + a) - f (x + a) ^ 2 = (f x - 1 / 2) ^ 2 := by
    rw [h₁ x]
    have hs_sq : (Real.sqrt (f x - f x ^ 2)) ^ 2 = f x - f x ^ 2 := Real.sq_sqrt h_nonneg
    have hexp : (1 / 2 + Real.sqrt (f x - f x ^ 2)) - (1 / 2 + Real.sqrt (f x - f x ^ 2)) ^ 2
        = 1 / 4 - (Real.sqrt (f x - f x ^ 2)) ^ 2 := by ring
    rw [hexp, hs_sq]
    ring
  have hx_half : (0 : ℝ) ≤ f x - 1 / 2 := by linarith
  have h_eq : x + 2 * a = x + a + a := by ring
  rw [h_eq, h₁ (x + a), h_mid, Real.sqrt_sq hx_half]
  ring
