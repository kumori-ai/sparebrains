import Mathlib

open scoped Nat
open scoped Real

/--
The function $f$ has the property that, for each real number $x,$ \[ f(x)+f(x-1) = x^2. \] If $f(19)=94,$ what is the remainder when $f(94)$ is divided by 1000? -/
theorem aime_1994_p3 (f : ℤ → ℤ) (h0 : ∀ x, f x + f (x - 1) = x ^ 2) (h1 : f 19 = 94) :
    f 94 % 1000 = 561 := by
  have h20 : f 20 = 306 := by
    have h := h0 20
    have e1 : (20 : ℤ) - 1 = 19 := by norm_num
    rw [e1, h1] at h
    norm_num at h
    linarith
  have h2 : ∀ x : ℤ, f x = f (x - 2) + (2 * x - 1) := by
    intro x
    have ha := h0 x
    have hb := h0 (x - 1)
    have hc : (x - 1) - 1 = x - 2 := by ring
    rw [hc] at hb
    have hd : x ^ 2 - (x - 1) ^ 2 = 2 * x - 1 := by ring
    linarith
  have key : ∀ m : ℕ, f (20 + 2 * (m : ℤ)) = 306 + 41 * (m : ℤ) + 2 * (m : ℤ) ^ 2 := by
    intro m
    induction m with
    | zero => simp [h20]
    | succ k ih =>
      push_cast
      have hs := h2 (20 + 2 * ((k : ℤ) + 1))
      have harg : (20 + 2 * ((k : ℤ) + 1)) - 2 = 20 + 2 * (k : ℤ) := by ring
      rw [harg, ih] at hs
      rw [hs]
      ring
  have h94 := key 37
  have e94 : (20 : ℤ) + 2 * ((37 : ℕ) : ℤ) = 94 := by norm_num
  rw [e94] at h94
  rw [h94]
  norm_num
