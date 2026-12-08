import Mathlib

open scoped Nat
open scoped Real

/--
Let $\mathbb{N}$ be the set of positive integers. Let $f$ be a function defined on $\mathbb{N}$, which satisfies the inequality $f(n + 1) > f(f(n))$ for all $n \in \mathbb{N}$. Prove that for any $n$ we have $f(n) = n.$ -/
theorem imo_1977_p6 (f : ℕ → ℕ) (h₀ : ∀ n, 0 < f n) (h₁ : ∀ n, 0 < n → f (f n) < f (n + 1)) :
    ∀ n, 0 < n → f n = n := by
  have key : ∀ k n, k ≤ n → k ≤ f n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact Nat.zero_le _
    | succ k ih =>
      intro n hn
      cases n with
      | zero =>
        exfalso
        omega
      | succ m =>
        show k + 1 ≤ f (m + 1)
        by_cases hm : m = 0
        · subst hm
          have hk : k = 0 := by omega
          subst hk
          have hpos := h₀ (0 + 1)
          omega
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
          have hkm : k ≤ m := by omega
          have h1k : k ≤ f m := ih m hkm
          have h2k : k ≤ f (f m) := ih (f m) h1k
          have hlt : f (f m) < f (m + 1) := h₁ m hmpos
          omega
  have hge : ∀ n, n ≤ f n := fun n => key n n le_rfl
  have hstep : ∀ n, 0 < n → f n < f (n + 1) := by
    intro n hn
    have h2 : f n ≤ f (f n) := hge (f n)
    have h3 : f (f n) < f (n + 1) := h₁ n hn
    omega
  have hmono : ∀ a d, 0 < a → f a ≤ f (a + d) := by
    intro a d ha
    induction d with
    | zero =>
      simp
    | succ d ih =>
      show f a ≤ f (a + (d + 1))
      have hpos : 0 < a + d := by omega
      have hlt : f (a + d) < f (a + d + 1) := hstep (a + d) hpos
      have heq : a + (d + 1) = a + d + 1 := by ring
      rw [heq]
      omega
  intro n hn
  have hge_n : n ≤ f n := hge n
  have hle_n : f n ≤ n := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨d, hd⟩ : ∃ d, f n = (n + 1) + d := ⟨f n - (n + 1), by omega⟩
    have hmono' : f (n + 1) ≤ f (f n) := by
      have h := hmono (n + 1) d (by omega)
      rw [← hd] at h
      exact h
    have hlt : f (f n) < f (n + 1) := h₁ n hn
    omega
  exact le_antisymm hle_n hge_n
