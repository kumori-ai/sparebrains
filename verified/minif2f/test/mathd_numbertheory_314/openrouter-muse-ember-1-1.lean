import Mathlib

open scoped Nat
open scoped Real

/-- Let $r$ be the remainder when $1342$ is divided by $13$.

Determine the smallest positive integer that has these two properties:

$\bullet~$ It is a multiple of $1342$.

$\bullet~$ Its remainder upon being divided by $13$ is smaller than $r$. -/
theorem mathd_numbertheory_314 (r : ℕ) (h₀ : r = 1342 % 13) :
    IsLeast {n : ℕ | 0 < n ∧ 1342 ∣ n ∧ n % 13 < r} 6710 := by
  have hr : r = 3 := by norm_num [h₀]
  refine ⟨⟨by norm_num, ⟨5, by norm_num⟩, by rw [hr]; norm_num⟩, ?_⟩
  intro n hn
  obtain ⟨hnpos, hdiv, hrem⟩ := hn
  obtain ⟨k, hk⟩ := hdiv
  rw [hr] at hrem
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp at hk
      omega
    · exact h
  have hk5 : 5 ≤ k := by
    by_contra hlt
    push_neg at hlt
    interval_cases k <;> rw [hk] at hrem <;> norm_num at hrem
  omega
