import Mathlib

open scoped Nat
open scoped Real

/--
Let $\mathbb{N}$ be the set of positive integers. Let $f$ be a function defined on $\mathbb{N}$, which satisfies the inequality $f(n + 1) > f(f(n))$ for all $n \in \mathbb{N}$. Prove that for any $n$ we have $f(n) = n.$ -/
theorem imo_1977_p6 (f : ℕ → ℕ) (h₀ : ∀ n, 0 < f n) (h₁ : ∀ n, 0 < n → f (f n) < f (n + 1)) :
    ∀ n, 0 < n → f n = n := by
  have h_ge_aux : ∀ k n : ℕ, k + 1 ≤ n → k + 1 ≤ f n := by
    intro k
    induction k with
    | zero =>
      intro n _
      have h := h₀ n
      omega
    | succ k ih =>
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm_ge : k + 1 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      have hfm : k + 1 ≤ f m := ih m hm_ge
      have hffm : k + 1 ≤ f (f m) := ih (f m) hfm
      have hlt : f (f m) < f (m + 1) := h₁ m hm_pos
      omega
  have h_ge : ∀ n : ℕ, 0 < n → n ≤ f n := by
    intro n hn
    have h := h_ge_aux (n - 1) n (by omega)
    have heq : n - 1 + 1 = n := by omega
    rwa [heq] at h
  have h_step : ∀ n : ℕ, 0 < n → f n < f (n + 1) := by
    intro n hn
    have h2 : f n ≤ f (f n) := h_ge (f n) (h₀ n)
    have h3 : f (f n) < f (n + 1) := h₁ n hn
    omega
  have h_mono_aux : ∀ d a : ℕ, 0 < a → f a ≤ f (a + d) := by
    intro d
    induction d with
    | zero =>
      intro a _
      exact le_refl _
    | succ d ih =>
      intro a ha
      have h1 : f a ≤ f (a + d) := ih a ha
      have h2 : f (a + d) < f (a + (d + 1)) := h_step (a + d) (by omega)
      exact le_trans h1 (le_of_lt h2)
  have h_mono : ∀ a b : ℕ, 0 < a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    have h := h_mono_aux (b - a) a ha
    have heq : a + (b - a) = b := by omega
    rwa [heq] at h
  intro n hn
  have hge : n ≤ f n := h_ge n hn
  have hle : f n ≤ n := by
    by_contra hcon
    push_neg at hcon
    have hmono : f (n + 1) ≤ f (f n) := h_mono (n + 1) (f n) (by omega) (by omega)
    have hlt : f (f n) < f (n + 1) := h₁ n hn
    omega
  exact le_antisymm hle hge
