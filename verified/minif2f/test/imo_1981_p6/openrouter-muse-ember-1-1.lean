import Mathlib

open scoped Nat
open scoped Real

/--
The function $f(x,y)$ satisfies: $f(0,y)=y+1, f(x+1,0) = f(x,1), f(x+1,y+1)=f(x,f(x+1,y))$ for all non-negative integers $x,y$. Find $f(4,1981)$. -/
theorem imo_1981_p6 (f : ℕ → ℕ → ℕ) (h₀ : ∀ y, f 0 y = y + 1) (h₁ : ∀ x, f (x + 1) 0 = f x 1)
    (h₂ : ∀ x y, f (x + 1) (y + 1) = f x (f (x + 1) y)) : ∀ y, f 4 (y + 1) = 2 ^ (f 4 y + 3) - 3 := by
  have hf1 : ∀ y, f 1 y = y + 2 := by
    intro y
    induction y with
    | zero =>
      have h := h₁ 0
      change f 1 0 = f 0 1 at h
      rw [h₀ 1] at h
      omega
    | succ y ih =>
      have h := h₂ 0 y
      change f 1 (y + 1) = f 0 (f 1 y) at h
      rw [h₀] at h
      show f 1 (y + 1) = y + 1 + 2
      omega
  have hf2 : ∀ y, f 2 y = 2 * y + 3 := by
    intro y
    induction y with
    | zero =>
      have h := h₁ 1
      change f 2 0 = f 1 1 at h
      rw [hf1 1] at h
      omega
    | succ y ih =>
      have h := h₂ 1 y
      change f 2 (y + 1) = f 1 (f 2 y) at h
      rw [hf1] at h
      show f 2 (y + 1) = 2 * (y + 1) + 3
      omega
  have hf3 : ∀ y, f 3 y + 3 = 2 ^ (y + 3) := by
    intro y
    induction y with
    | zero =>
      have h := h₁ 2
      change f 3 0 = f 2 1 at h
      rw [h, hf2 1]
      norm_num
    | succ y ih =>
      have h := h₂ 2 y
      change f 3 (y + 1) = f 2 (f 3 y) at h
      rw [hf2] at h
      show f 3 (y + 1) + 3 = 2 ^ (y + 1 + 3)
      have hpow : (2 : ℕ) ^ (y + 1 + 3) = 2 * 2 ^ (y + 3) := by
        rw [show y + 1 + 3 = (y + 3) + 1 by ring, pow_succ]; ring
      omega
  intro y
  have h := h₂ 3 y
  change f 4 (y + 1) = f 3 (f 4 y) at h
  have h3 := hf3 (f 4 y)
  omega
