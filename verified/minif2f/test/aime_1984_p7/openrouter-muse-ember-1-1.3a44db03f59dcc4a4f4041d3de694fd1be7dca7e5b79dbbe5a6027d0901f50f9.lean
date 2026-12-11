import Mathlib

open scoped Nat
open scoped Real

/--
The function $f$ is defined on the set of integers and satisfies \[ f(n)=\begin{cases} n-3 & \text{if } n\ge 1000 \\ f(f(n+5)) & \text{if } n< 1000\end{cases}  \] Find $f(84)$. -/
theorem aime_1984_p7 (f : ℤ → ℤ) (h₀ : ∀ n, 1000 ≤ n → f n = n - 3)
    (h₁ : ∀ n, n < 1000 → f n = f (f (n + 5))) : f 84 = 997 := by
  have hf1000 : f 1000 = 997 := by
    rw [h₀ 1000 (by norm_num)]; norm_num
  have hf1001 : f 1001 = 998 := by
    rw [h₀ 1001 (by norm_num)]; norm_num
  have hf1002 : f 1002 = 999 := by
    rw [h₀ 1002 (by norm_num)]; norm_num
  have hf1003 : f 1003 = 1000 := by
    rw [h₀ 1003 (by norm_num)]; norm_num
  have hf1004 : f 1004 = 1001 := by
    rw [h₀ 1004 (by norm_num)]; norm_num
  have e999 : f 999 = 998 := by
    rw [h₁ 999 (by norm_num), show (999 : ℤ) + 5 = 1004 by norm_num, hf1004, hf1001]
  have e998 : f 998 = 997 := by
    rw [h₁ 998 (by norm_num), show (998 : ℤ) + 5 = 1003 by norm_num, hf1003, hf1000]
  have e997 : f 997 = 998 := by
    rw [h₁ 997 (by norm_num), show (997 : ℤ) + 5 = 1002 by norm_num, hf1002, e999]
  have e996 : f 996 = 997 := by
    rw [h₁ 996 (by norm_num), show (996 : ℤ) + 5 = 1001 by norm_num, hf1001, e998]
  have e995 : f 995 = 998 := by
    rw [h₁ 995 (by norm_num), show (995 : ℤ) + 5 = 1000 by norm_num, hf1000, e997]
  have key : ∀ k : ℕ, ∀ n : ℤ, 995 - 5 * (k : ℤ) ≤ n → n ≤ 999 →
      f n = 997 + n % 2 := by
    intro k
    induction k with
    | zero =>
        intro n hn1 hn2
        norm_num at hn1
        interval_cases n <;> norm_num [e995, e996, e997, e998, e999]
    | succ k ih =>
        intro n hn1 hn2
        push_cast at hn1
        by_cases hge : 995 - 5 * (k : ℤ) ≤ n
        · exact ih n hge hn2
        · have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
          have hn5_low : 995 - 5 * (k : ℤ) ≤ n + 5 := by linarith
          have hn5_high : n + 5 ≤ 999 := by linarith
          have hfn5 := ih (n + 5) hn5_low hn5_high
          have hf997 := ih 997 (by linarith) (by norm_num)
          have hf998 := ih 998 (by linarith) (by norm_num)
          norm_num at hf997 hf998
          have hmod : (n + 5) % 2 = 0 ∨ (n + 5) % 2 = 1 := by omega
          rcases hmod with hr | hr
          · have h1 : f (n + 5) = 997 := by rw [hfn5, hr]; norm_num
            rw [h₁ n (by linarith), h1, hf997]
            omega
          · have h1 : f (n + 5) = 998 := by rw [hfn5, hr]; norm_num
            rw [h₁ n (by linarith), h1, hf998]
            omega
  have h84 := key 183 84 (by norm_num) (by norm_num)
  norm_num at h84
  exact h84
