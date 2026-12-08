import Mathlib

open scoped Nat
open scoped Real

/--
What is the smallest positive integer $N$ such that the value $7 + (30 \times N)$ is not a prime number? -/
theorem mathd_numbertheory_150 : IsLeast {n | ¬Nat.Prime (7 + 30 * n)} 6 := by
  refine ⟨?_, ?_⟩
  · show ¬ Nat.Prime (7 + 30 * 6)
    norm_num
  · intro n hn
    simp only [Set.mem_setOf_eq] at hn
    by_contra hlt
    push_neg at hlt
    interval_cases n <;> norm_num at hn
