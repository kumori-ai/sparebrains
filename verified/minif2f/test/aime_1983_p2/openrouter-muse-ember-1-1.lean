import Mathlib

open scoped Nat
open scoped Real

/--
Let $f(x) = |x - p| + |x - 15| + |x - p - 15|$, where $0 < p < 15$.  Determine the minimum value taken by $f(x)$ for $x$ in the interval $p \le x \le 15$. -/
theorem aime_1983_p2 (p : ℝ) (f : ℝ → ℝ) (h₀ : 0 < p ∧ p < 15)
    (h₂ : ∀ x, f x = abs (x - p) + abs (x - 15) + abs (x - p - 15)) : IsLeast (f '' Set.Icc p 15) 15 := by
  obtain ⟨hp0, hp15⟩ := h₀
  refine ⟨?_, ?_⟩
  · refine ⟨15, ⟨le_of_lt hp15, le_refl 15⟩, ?_⟩
    rw [h₂ 15]
    have h1 : abs ((15 : ℝ) - p) = 15 - p := abs_of_nonneg (by linarith)
    have h2 : abs ((15 : ℝ) - 15) = 0 := by simp
    have h3 : abs ((15 : ℝ) - p - 15) = p := by
      rw [abs_of_nonpos (by linarith : (15 : ℝ) - p - 15 ≤ 0)]
      ring
    rw [h1, h2, h3]
    ring
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hpx, hx15⟩ := hx
    rw [h₂ x]
    have e1 : abs (x - p) = x - p := abs_of_nonneg (by linarith)
    have e2 : abs (x - 15) = 15 - x := by
      rw [abs_of_nonpos (by linarith : x - 15 ≤ 0)]
      ring
    have e3 : abs (x - p - 15) = p + 15 - x := by
      rw [abs_of_nonpos (by linarith : x - p - 15 ≤ 0)]
      ring
    rw [e1, e2, e3]
    linarith
