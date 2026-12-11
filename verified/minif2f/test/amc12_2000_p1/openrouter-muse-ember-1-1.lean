import Mathlib

open scoped Nat
open scoped Real

/--
In the year $ 2001$, the United States will host the International Mathematical Olympiad. Let $ I$, $ M$, and $ O$ be distinct positive integers such that the product $ I\cdot M \cdot O ={} 2001$. What's the largest possible value of the sum $ I +{} M +{} O$?

$ \textbf{(A)}\  23 \qquad \textbf{(B)}\ 55 \qquad \textbf{(C)}\  99 \qquad \textbf{(D)}\  111 \qquad \textbf{(E)}\ 671$ -/
theorem amc12_2000_p1 :
    IsGreatest
      { i + m + o |
        (i : ℕ) (m : ℕ) (o : ℕ)
        (h₀ : i ≠ 0 ∧ m ≠ 0 ∧ o ≠ 0 ∧ i ≠ m ∧ i ≠ o ∧ m ≠ o)
        (h₁ : i*m*o = 2001)}
      671 := by
  have key : ∀ a b c : ℕ, a < b → b < c → a * b * c = 2001 → a + b + c ≤ 671 := by
    intro a b c hab hbc hp
    have ha1 : 1 ≤ a := by
      by_contra h
      push_neg at h
      interval_cases a
      simp at hp
    have ha12 : a ≤ 12 := by
      by_contra h
      push_neg at h
      have ha13 : 13 ≤ a := by omega
      have hb14 : 14 ≤ b := by omega
      have hc15 : 15 ≤ c := by omega
      have hle : 13 * 14 * 15 ≤ a * b * c :=
        Nat.mul_le_mul (Nat.mul_le_mul ha13 hb14) hc15
      norm_num at hle
      omega
    have hb44 : b ≤ 44 := by
      by_contra h
      push_neg at h
      have hb45 : 45 ≤ b := by omega
      have hc46 : 46 ≤ c := by omega
      have hle : 1 * 45 * 46 ≤ a * b * c :=
        Nat.mul_le_mul (Nat.mul_le_mul ha1 hb45) hc46
      norm_num at hle
      omega
    interval_cases a <;> interval_cases b <;> omega
  refine ⟨?_, ?_⟩
  · exact ⟨1, 3, 667, by norm_num, by norm_num, rfl⟩
  · intro x hx
    obtain ⟨i, m, o, h0, hp, rfl⟩ := hx
    have him : i < m ∨ m < i := lt_or_gt_of_ne h0.2.2.2.1
    have hio : i < o ∨ o < i := lt_or_gt_of_ne h0.2.2.2.2.1
    have hmo : m < o ∨ o < m := lt_or_gt_of_ne h0.2.2.2.2.2
    rcases him with him | him <;> rcases hio with hio | hio <;> rcases hmo with hmo | hmo
    · have hle := key i m o him hmo hp
      omega
    · have hle := key i o m hio hmo (by linear_combination hp)
      omega
    · omega
    · have hle := key o i m hio him (by linear_combination hp)
      omega
    · have hle := key m i o him hio (by linear_combination hp)
      omega
    · omega
    · have hle := key m o i hmo hio (by linear_combination hp)
      omega
    · have hle := key o m i hmo him (by linear_combination hp)
      omega
