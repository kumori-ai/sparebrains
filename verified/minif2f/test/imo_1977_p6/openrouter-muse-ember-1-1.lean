import Mathlib

open scoped Nat
open scoped Real

/--
Let $\mathbb{N}$ be the set of positive integers. Let $f$ be a function defined on $\mathbb{N}$, which satisfies the inequality $f(n + 1) > f(f(n))$ for all $n \in \mathbb{N}$. Prove that for any $n$ we have $f(n) = n.$ -/
theorem imo_1977_p6 (f : ℕ → ℕ) (h₀ : ∀ n, 0 < f n) (h₁ : ∀ n, 0 < n → f (f n) < f (n + 1)) :
    ∀ n, 0 < n → f n = n := by
  have hge : ∀ k n : ℕ, k ≤ n → k ≤ f n := by
    intro k
    induction k with
    | zero =>
        intro n _
        exact Nat.zero_le _
    | succ k ih =>
        intro n hn
        by_cases hk : k = 0
        · subst hk
          have hpos := h₀ n
          omega
        · have hk1 : 1 ≤ k := by omega
          have hn1 : 0 < n - 1 := by omega
          have hlt := h₁ (n - 1) hn1
          have heq : n - 1 + 1 = n := by omega
          rw [heq] at hlt
          have h1le : k ≤ f (n - 1) := ih (n - 1) (by omega)
          have h2le : k ≤ f (f (n - 1)) := ih (f (n - 1)) h1le
          omega
  have hstep : ∀ n : ℕ, 0 < n → f n < f (n + 1) := by
    intro n hn
    have hlt := h₁ n hn
    have hle : f n ≤ f (f n) := hge (f n) (f n) le_rfl
    omega
  have hmono_aux : ∀ d b : ℕ, 1 ≤ b → f b ≤ f (b + d) := by
    intro d
    induction d with
    | zero =>
        intro b _
        simp
    | succ d ih =>
        intro b hb
        have h1 := ih b hb
        have h2 := hstep (b + d) (by omega)
        show f b ≤ f (b + d + 1)
        omega
  have hmono : ∀ a b : ℕ, 1 ≤ b → b ≤ a → f b ≤ f a := by
    intro a b hb hba
    have h := hmono_aux (a - b) b hb
    have heq : b + (a - b) = a := by omega
    rw [heq] at h
    exact h
  intro n hn
  have hge_n : n ≤ f n := hge n n le_rfl
  have hle_n : f n ≤ n := by
    by_contra hnot
    push_neg at hnot
    have hmono_le : f (n + 1) ≤ f (f n) := hmono (f n) (n + 1) (by omega) (by omega)
    have hlt := h₁ n hn
    omega
  exact le_antisymm hle_n hge_n
