import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer $N$ such that the value $7 + (30 \times N)$ is not a prime number? -/
theorem mathd_numbertheory_150 : IsLeast {n | ¬Nat.Prime (7 + 30 * n)} 6 := by
  constructor
  · show ¬Nat.Prime (7 + 30 * 6)
    intro hprime
    have hdvd : 11 ∣ (7 + 30 * 6) := ⟨17, by norm_num⟩
    rcases (Nat.Prime.eq_one_or_self_of_dvd hprime 11 hdvd) with h | h <;> norm_num at h
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn
    by_contra hlt
    push_neg at hlt
    interval_cases n <;> exact hn (by norm_num)
