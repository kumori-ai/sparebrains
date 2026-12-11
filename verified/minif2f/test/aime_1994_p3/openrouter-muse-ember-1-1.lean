import Mathlib

open scoped Nat
open scoped Real

/--
The function $f$ has the property that, for each real number $x,$ \[ f(x)+f(x-1) = x^2. \] If $f(19)=94,$ what is the remainder when $f(94)$ is divided by 1000? -/
theorem aime_1994_p3 (f : ℤ → ℤ) (h0 : ∀ x, f x + f (x - 1) = x ^ 2) (h1 : f 19 = 94) :
    f 94 % 1000 = 561 := by
  have step2 : ∀ n : ℤ, f (n + 2) = f n + 2 * n + 3 := by
    intro n
    have e1 := h0 (n + 2)
    have e2 := h0 (n + 1)
    have s1 : n + 2 - 1 = n + 1 := by ring
    have s2 : n + 1 - 1 = n := by ring
    rw [s1] at e1
    rw [s2] at e2
    linear_combination e1 - e2
  have h20 : f 20 = 306 := by
    have e := h0 20
    have s : (20 : ℤ) - 1 = 19 := by norm_num
    rw [s, h1] at e
    norm_num at e
    linarith
  have key : ∀ k : ℕ, f (20 + 2 * (k : ℤ)) = 2 * (k : ℤ) ^ 2 + 41 * (k : ℤ) + 306 := by
    intro k
    induction k with
    | zero => simpa using h20
    | succ k ih =>
      have harg : (20 : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) = (20 + 2 * (k : ℤ)) + 2 := by
        push_cast
        ring
      rw [harg, step2, ih]
      push_cast
      ring
  have h94 : f 94 = 4561 := by
    have h := key 37
    norm_num at h
    exact h
  rw [h94]
  norm_num
