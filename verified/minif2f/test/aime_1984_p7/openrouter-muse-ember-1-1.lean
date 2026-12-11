import Mathlib

open scoped Nat
open scoped Real

/--
The function $f$ is defined on the set of integers and satisfies \[ f(n)=\begin{cases} n-3 & \text{if } n\ge 1000 \\ f(f(n+5)) & \text{if } n< 1000\end{cases}  \] Find $f(84)$. -/
theorem aime_1984_p7 (f : ℤ → ℤ) (h₀ : ∀ n, 1000 ≤ n → f n = n - 3)
    (h₁ : ∀ n, n < 1000 → f n = f (f (n + 5))) : f 84 = 997 := by
  have key : ∀ d : ℕ, ∀ n : ℤ, n = 999 - (d : ℤ) → 84 ≤ n → f n = 997 + n % 2 := by
    intro d
    refine Nat.strong_induction_on d (fun d IH => ?_)
    intro n hn hn84
    have hn999 : n ≤ 999 := by omega
    have hfn : f n = f (f (n + 5)) := h₁ n (by omega)
    by_cases hcase : 995 ≤ n
    · have hf5 : f (n + 5) = n + 2 := by
        have h := h₀ (n + 5) (by omega)
        omega
      rw [hfn, hf5]
      by_cases hcase2 : 998 ≤ n
      · have hf2 : f (n + 2) = n - 1 := by
          have h := h₀ (n + 2) (by omega)
          omega
        rw [hf2]
        omega
      · have hd2 : 2 ≤ d := by omega
        have hIH := IH (d - 2) (by omega) (n + 2) (by omega) (by omega)
        rw [hIH]
        omega
    · have hd5 : 5 ≤ d := by omega
      have hIH5 := IH (d - 5) (by omega) (n + 5) (by omega) (by omega)
      rw [hfn, hIH5]
      have hmod : (n + 5) % 2 = 0 ∨ (n + 5) % 2 = 1 := by omega
      rcases hmod with hm | hm
      · have hm997 : 997 + (n + 5) % 2 = 997 := by omega
        rw [hm997]
        have hIH997 := IH 2 (by omega) 997 (by norm_num) (by norm_num)
        rw [hIH997]
        omega
      · have hm998 : 997 + (n + 5) % 2 = 998 := by omega
        rw [hm998]
        have hIH998 := IH 1 (by omega) 998 (by norm_num) (by norm_num)
        rw [hIH998]
        omega
  have h84 := key 915 84 (by norm_num) (by norm_num)
  rw [h84]
  norm_num
