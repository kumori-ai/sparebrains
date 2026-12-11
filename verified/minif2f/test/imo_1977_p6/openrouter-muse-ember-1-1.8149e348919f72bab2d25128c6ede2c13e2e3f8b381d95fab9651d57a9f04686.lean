import Mathlib

open scoped Nat
open scoped Real

/--
Let $\mathbb{N}$ be the set of positive integers. Let $f$ be a function defined on $\mathbb{N}$, which satisfies the inequality $f(n + 1) > f(f(n))$ for all $n \in \mathbb{N}$. Prove that for any $n$ we have $f(n) = n.$ -/
theorem imo_1977_p6 (f : ℕ → ℕ) (h₀ : ∀ n, 0 < f n) (h₁ : ∀ n, 0 < n → f (f n) < f (n + 1)) :
    ∀ n, 0 < n → f n = n := by
  have key : ∀ k n, k + 1 ≤ n → k + 1 ≤ f n := by
    intro k
    induction k with
    | zero =>
        intro n hn
        have hpos := h₀ n
        omega
    | succ k ih =>
        intro n hn
        have ht_pos : 0 < n - 1 := by omega
        have ht_ge : k + 1 ≤ n - 1 := by omega
        have hft : k + 1 ≤ f (n - 1) := ih (n - 1) ht_ge
        have hfft : k + 1 ≤ f (f (n - 1)) := ih (f (n - 1)) hft
        have hlt : f (f (n - 1)) < f ((n - 1) + 1) := h₁ (n - 1) ht_pos
        have hn_eq : (n - 1) + 1 = n := by omega
        rw [hn_eq] at hlt
        omega
  have hge : ∀ n, 0 < n → n ≤ f n := by
    intro n hn
    have h := key (n - 1) n (by omega)
    omega
  have hstep : ∀ n, 0 < n → f n < f (n + 1) := by
    intro n hn
    have hle : f n ≤ f (f n) := hge (f n) (h₀ n)
    have h2 := h₁ n hn
    omega
  have hmono_aux : ∀ d a, 0 < a → f a ≤ f (a + d) := by
    intro d
    induction d with
    | zero =>
        intro a ha
        simp
    | succ d ih =>
        intro a ha
        have h1 := ih a ha
        have h2 : f (a + d) < f (a + (d + 1)) := by
          have h := hstep (a + d) (by omega)
          rwa [show a + (d + 1) = (a + d) + 1 from by ring]
        exact le_trans h1 (le_of_lt h2)
  have hmono : ∀ a b, 0 < a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    exact hmono_aux d a ha
  intro n hn
  have hge_n : n ≤ f n := hge n hn
  have hle : f n ≤ n := by
    by_contra hcon
    have hlt_n : n < f n := Nat.lt_of_not_ge hcon
    have hmono' : f (n + 1) ≤ f (f n) := hmono (n + 1) (f n) (by omega) (by omega)
    have hlt : f (f n) < f (n + 1) := h₁ n hn
    omega
  exact le_antisymm hle hge_n
