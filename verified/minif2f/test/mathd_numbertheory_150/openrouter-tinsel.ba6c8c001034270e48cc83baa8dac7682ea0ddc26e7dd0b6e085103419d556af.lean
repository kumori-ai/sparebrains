import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer $N$ such that the value $7 + (30 \times N)$ is not a prime number? -/
theorem mathd_numbertheory_150 : IsLeast {n | ¬Nat.Prime (7 + 30 * n)} 6 := by
  refine ⟨?_, ?_⟩
  · show ¬Nat.Prime (7 + 30 * 6)
    intro h
    have hdvd : 11 ∣ 7 + 30 * 6 := by norm_num
    rcases h.eq_one_or_self_of_dvd 11 hdvd with h1 | h1 <;> norm_num at h1
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn
    rcases lt_or_ge n 6 with hlt | hge
    · interval_cases n <;> norm_num at hn
    · exact hge
