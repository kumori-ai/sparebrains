import Mathlib

open scoped Nat
open scoped Real

/--
The function $f(n)$ is defined on the positive integers and takes non-negative integer values. $f(2)=0,f(3)>0,f(9999)=3333$ and for all $m,n:$ \[ f(m+n)-f(m)-f(n)=0 \text{ or } 1. \] Determine $f(1982)$. -/
theorem imo_1982_p1 (f : ℕ → ℕ)
    (h₀ : ∀ m n, 0 < m ∧ 0 < n → (f (m + n) - f m - f n : ℤ) = 0 ∨ (f (m + n) - f m - f n : ℤ) = 1)
    (h₁ : f 2 = 0) (h₂ : 0 < f 3) (h₃ : f 9999 = 3333) : f 1982 = 660 := by
  have mult_bounds : ∀ (m k : ℕ), 0 < m → 0 < k →
      (k : ℤ) * (f m : ℤ) ≤ (f (k * m) : ℤ) ∧
      (f (k * m) : ℤ) ≤ (k : ℤ) * (f m : ℤ) + (k : ℤ) - 1 := by
    intro m k hm hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < (k + 1) * m := Nat.mul_pos (by omega) hm
      have h := h₀ ((k + 1) * m) m ⟨hpos, hm⟩
      have heq : (k + 1 + 1) * m = (k + 1) * m + m := by ring
      rw [heq]
      push_cast at ih ⊢
      rcases h with h | h <;> constructor <;> linarith [ih.1, ih.2]
  have hA := mult_bounds 1982 9999 (by norm_num) (by norm_num)
  have hB := mult_bounds 9999 1982 (by norm_num) (by norm_num)
  have heq : 9999 * 1982 = 1982 * 9999 := by ring
  rw [heq] at hA
  rw [h₃] at hB
  have hA1 := hA.1
  have hA2 := hA.2
  have hB1 := hB.1
  have hB2 := hB.2
  push_cast at hA1 hA2 hB1 hB2
  have hcast : (f 1982 : ℤ) = 660 := by omega
  exact_mod_cast hcast
