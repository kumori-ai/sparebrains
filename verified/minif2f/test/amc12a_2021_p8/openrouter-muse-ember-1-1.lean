import Mathlib

open scoped Nat
open scoped Real

/--
A sequence of numbers is defined by $D_0=0,D_1=0,D_2=1$ and $D_n=D_{n-1}+D_{n-3}$ for $n\ge 3$. What are the parities (evenness or oddness) of the triple of numbers $(D_{2021},D_{2022},D_{2023})$, where $E$ denotes even and $O$ denotes odd?

$\textbf{(A) }(O,E,O) \qquad \textbf{(B) }(E,E,O) \qquad \textbf{(C) }(E,O,E) \qquad \textbf{(D) }(O,O,E) \qquad \textbf{(E) }(O,O,O)$ -/
theorem amc12a_2021_p8 (d : ℕ → ℕ) (h₀ : d 0 = 0) (h₁ : d 1 = 0) (h₂ : d 2 = 1)
    (h₃ : ∀ n ≥ 3, d n = d (n - 1) + d (n - 3)) : Even (d 2021) ∧ Odd (d 2022) ∧ Even (d 2023) := by
  have hd3 : d 3 = 1 := by
    have h := h₃ 3 (by norm_num)
    norm_num [h₀, h₂] at h
    exact h
  have hd4 : d 4 = 1 := by
    have h := h₃ 4 (by norm_num)
    norm_num [hd3, h₁] at h
    exact h
  have hd5 : d 5 = 2 := by
    have h := h₃ 5 (by norm_num)
    norm_num [hd4, h₂] at h
    exact h
  have hd6 : d 6 = 3 := by
    have h := h₃ 6 (by norm_num)
    norm_num [hd5, hd3] at h
    exact h
  have hd7 : d 7 = 4 := by
    have h := h₃ 7 (by norm_num)
    norm_num [hd6, hd4] at h
    exact h
  have hd8 : d 8 = 6 := by
    have h := h₃ 8 (by norm_num)
    norm_num [hd7, hd5] at h
    exact h
  have hd9 : d 9 = 9 := by
    have h := h₃ 9 (by norm_num)
    norm_num [hd8, hd6] at h
    exact h
  have period7 : ∀ n, d (n + 7) % 2 = d n % 2 ∧ d (n + 8) % 2 = d (n + 1) % 2 ∧
      d (n + 9) % 2 = d (n + 2) % 2 := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · norm_num [hd7, h₀]
        · norm_num [hd8, h₁]
        · norm_num [hd9, h₂]
    | succ n ih =>
        obtain ⟨ih1, ih2, ih3⟩ := ih
        refine ⟨ih2, ih3, ?_⟩
        have h10 : d (n + 10) = d (n + 9) + d (n + 7) := by
          have h := h₃ (n + 10) (by omega)
          have e1 : n + 10 - 1 = n + 9 := by omega
          have e2 : n + 10 - 3 = n + 7 := by omega
          rw [e1, e2] at h
          exact h
        have h3' : d (n + 3) = d (n + 2) + d n := by
          have h := h₃ (n + 3) (by omega)
          have e1 : n + 3 - 1 = n + 2 := by omega
          have e2 : n + 3 - 3 = n := by omega
          rw [e1, e2] at h
          exact h
        show d (n + 10) % 2 = d (n + 3) % 2
        rw [h10, h3', Nat.add_mod, Nat.add_mod, ih3, ih1]
        simp [Nat.add_mod]
  have iter : ∀ k n, d (n + 7 * k) % 2 = d n % 2 := by
    intro k
    induction k with
    | zero =>
        intro n
        simp
    | succ k ih =>
        intro n
        show d (n + 7 * (k + 1)) % 2 = d n % 2
        have e : n + 7 * (k + 1) = (n + 7 * k) + 7 := by ring
        rw [e, (period7 (n + 7 * k)).1, ih n]
  have p2021 : d 2021 % 2 = 0 := by
    have h := iter 288 5
    have e : 5 + 7 * 288 = 2021 := by norm_num
    rw [e, hd5] at h
    exact h
  have p2022 : d 2022 % 2 = 1 := by
    have h := iter 288 6
    have e : 6 + 7 * 288 = 2022 := by norm_num
    rw [e, hd6] at h
    exact h
  have p2023 : d 2023 % 2 = 0 := by
    have h := iter 289 0
    have e : 0 + 7 * 289 = 2023 := by norm_num
    rw [e, h₀] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.even_iff.mpr p2021
  · exact Nat.odd_iff.mpr p2022
  · exact Nat.even_iff.mpr p2023
