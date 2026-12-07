import Mathlib

open scoped Nat
open scoped Real

/--
Let $f(x) = |x - p| + |x - 15| + |x - p - 15|$, where $0 < p < 15$.  Determine the minimum value taken by $f(x)$ for $x$ in the interval $p \le x \le 15$. -/
theorem aime_1983_p2 (p : ℝ) (f : ℝ → ℝ) (h₀ : 0 < p ∧ p < 15)
    (h₂ : ∀ x, f x = abs (x - p) + abs (x - 15) + abs (x - p - 15)) : IsLeast (f '' Set.Icc p 15) 15 := by
  obtain ⟨hp0, hp15⟩ := h₀
  constructor
  · refine ⟨15, ⟨hp15.le, le_refl 15⟩, ?_⟩
    rw [h₂]
    have e1 : abs (15 - p) = 15 - p := abs_of_nonneg (by linarith)
    have e2 : abs (15 - (15 : ℝ)) = 0 := by simp
    have e3 : abs (15 - p - 15) = p := by
      have h : (15 - p - 15 : ℝ) = -p := by ring
      rw [h, abs_neg, abs_of_pos hp0]
    rw [e1, e2, e3]
    linarith
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hpx, hx15⟩ := hx
    rw [h₂]
    have e1 : abs (x - p) = x - p := abs_of_nonneg (by linarith)
    have e2 : abs (x - 15) = 15 - x := by
      rw [abs_of_nonpos (by linarith : x - 15 ≤ 0)]
      ring
    have e3 : abs (x - p - 15) = p + 15 - x := by
      rw [abs_of_nonpos (by linarith : x - p - 15 ≤ 0)]
      ring
    rw [e1, e2, e3]
    linarith
