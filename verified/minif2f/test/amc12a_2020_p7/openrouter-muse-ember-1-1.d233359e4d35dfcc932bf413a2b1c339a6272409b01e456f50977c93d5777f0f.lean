import Mathlib

open scoped Nat
open scoped Real

/--
Seven cubes, whose volumes are $1$, $8$, $27$, $64$, $125$, $216$, and $343$ cubic units, are stacked vertically to form a tower in which the volumes of the cubes decrease from bottom to top. Except for the bottom cube, the bottom face of each cube lies completely on top of the cube below it. What is the total surface area of the tower (including the bottom) in square units?

$\textbf{(A) } 644    \qquad \textbf{(B) } 658   \qquad \textbf{(C) } 664   \qquad \textbf{(D) } 720   \qquad \textbf{(E) } 749$ -/
theorem amc12a_2020_p7 (a : ℕ → ℕ) (h₀ : a 0 ^ 3 = 1) (h₁ : a 1 ^ 3 = 8) (h₂ : a 2 ^ 3 = 27)
    (h₃ : a 3 ^ 3 = 64) (h₄ : a 4 ^ 3 = 125) (h₅ : a 5 ^ 3 = 216) (h₆ : a 6 ^ 3 = 343) :
    (↑(∑ k ∈ Finset.range 7, 6 * a k ^ 2 :) - ↑(2 * ∑ k ∈ Finset.range 6, a k ^ 2 :)) = (658 : ℤ) := by
  have ha0 : a 0 = 1 := by
    have hle : a 0 ≤ 1 := by
      by_contra h
      push_neg at h
      have h2 : (2 : ℕ) ^ 3 ≤ a 0 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₀] at h2
      norm_num at h2
    have hge : 1 ≤ a 0 := by
      by_contra h
      push_neg at h
      have h2 : a 0 ^ 3 ≤ (0 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₀] at h2
      norm_num at h2
    omega
  have ha1 : a 1 = 2 := by
    have hle : a 1 ≤ 2 := by
      by_contra h
      push_neg at h
      have h2 : (3 : ℕ) ^ 3 ≤ a 1 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₁] at h2
      norm_num at h2
    have hge : 2 ≤ a 1 := by
      by_contra h
      push_neg at h
      have h2 : a 1 ^ 3 ≤ (1 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₁] at h2
      norm_num at h2
    omega
  have ha2 : a 2 = 3 := by
    have hle : a 2 ≤ 3 := by
      by_contra h
      push_neg at h
      have h2 : (4 : ℕ) ^ 3 ≤ a 2 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₂] at h2
      norm_num at h2
    have hge : 3 ≤ a 2 := by
      by_contra h
      push_neg at h
      have h2 : a 2 ^ 3 ≤ (2 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₂] at h2
      norm_num at h2
    omega
  have ha3 : a 3 = 4 := by
    have hle : a 3 ≤ 4 := by
      by_contra h
      push_neg at h
      have h2 : (5 : ℕ) ^ 3 ≤ a 3 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₃] at h2
      norm_num at h2
    have hge : 4 ≤ a 3 := by
      by_contra h
      push_neg at h
      have h2 : a 3 ^ 3 ≤ (3 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₃] at h2
      norm_num at h2
    omega
  have ha4 : a 4 = 5 := by
    have hle : a 4 ≤ 5 := by
      by_contra h
      push_neg at h
      have h2 : (6 : ℕ) ^ 3 ≤ a 4 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₄] at h2
      norm_num at h2
    have hge : 5 ≤ a 4 := by
      by_contra h
      push_neg at h
      have h2 : a 4 ^ 3 ≤ (4 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₄] at h2
      norm_num at h2
    omega
  have ha5 : a 5 = 6 := by
    have hle : a 5 ≤ 6 := by
      by_contra h
      push_neg at h
      have h2 : (7 : ℕ) ^ 3 ≤ a 5 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₅] at h2
      norm_num at h2
    have hge : 6 ≤ a 5 := by
      by_contra h
      push_neg at h
      have h2 : a 5 ^ 3 ≤ (5 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₅] at h2
      norm_num at h2
    omega
  have ha6 : a 6 = 7 := by
    have hle : a 6 ≤ 7 := by
      by_contra h
      push_neg at h
      have h2 : (8 : ℕ) ^ 3 ≤ a 6 ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₆] at h2
      norm_num at h2
    have hge : 7 ≤ a 6 := by
      by_contra h
      push_neg at h
      have h2 : a 6 ^ 3 ≤ (6 : ℕ) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le _) (by omega) 3
      rw [h₆] at h2
      norm_num at h2
    omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha2, ha3, ha4, ha5, ha6]
  norm_num
