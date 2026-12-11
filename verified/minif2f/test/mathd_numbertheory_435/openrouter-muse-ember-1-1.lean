import Mathlib

open scoped Nat
open scoped Real

/--
Find the smallest positive integer $k$ such that, for every positive integer $n$, $6n+k$ is relatively prime to each of $6n+3$, $6n+2$, and $6n+1$. -/
theorem mathd_numbertheory_435 (k : ℕ) (h₀ : 0 < k) (h₁ : ∀ n, gcd (6 * n + k) (6 * n + 3) = 1)
    (h₂ : ∀ n, gcd (6 * n + k) (6 * n + 2) = 1) (h₃ : ∀ n, gcd (6 * n + k) (6 * n + 1) = 1) :
    5 ≤ k := by
  by_contra hlt
  have hk : k < 5 := by omega
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h := h₃ 1
    norm_num at h
  · have h := h₂ 1
    norm_num at h
  · have h := h₁ 1
    norm_num at h
  · have h := h₂ 1
    first
      | (change Nat.gcd 10 8 = 1 at h; norm_num at h)
      | exact absurd h (by decide)
