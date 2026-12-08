import Mathlib

open scoped Nat
open scoped Real

/-- Let $r$ be the remainder when $1342$ is divided by $13$.

Determine the smallest positive integer that has these two properties:

$\bullet~$ It is a multiple of $1342$.

$\bullet~$ Its remainder upon being divided by $13$ is smaller than $r$. -/
theorem mathd_numbertheory_314 (r : ℕ) (h₀ : r = 1342 % 13) :
    IsLeast {n : ℕ | 0 < n ∧ 1342 ∣ n ∧ n % 13 < r} 6710 := by
  have hr : r = 3 := by
    rw [h₀]
  subst hr
  refine ⟨⟨by norm_num, ⟨5, by norm_num⟩, by norm_num⟩, ?_⟩
  intro n hn
  obtain ⟨hnpos, ⟨k, hk⟩, hmod⟩ := hn
  have hkpos : 0 < k := by omega
  have h5 : 5 ≤ k := by
    by_contra hlt
    have hlt' : k < 5 := by omega
    interval_cases k <;> rw [hk] at hmod <;> norm_num at hmod
  rw [hk]
  omega
