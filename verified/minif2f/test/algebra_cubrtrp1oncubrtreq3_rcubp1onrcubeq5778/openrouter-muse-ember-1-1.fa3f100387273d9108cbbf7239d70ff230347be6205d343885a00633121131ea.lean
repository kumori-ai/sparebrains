import Mathlib

open scoped Nat
open scoped Real

theorem algebra_cubrtrp1oncubrtreq3_rcubp1onrcubeq5778 (r : ℝ)
    (h₀ : r ^ ((1 : ℝ) / 3) + 1 / r ^ ((1 : ℝ) / 3) = 3)
    (h₁ : 0 < r) : r ^ 3 + 1 / r ^ 3 = 5778 := by
  have key : ∀ a b : ℝ, a + b = 3 → a * b = 1 → a ^ 9 + b ^ 9 = 5778 := by
    intro a b hsum hab
    have s2 : a ^ 2 + b ^ 2 = 7 := by
      have id : a ^ 2 + b ^ 2 = (a + b) * (a + b) - 2 * (a * b) := by ring
      rw [id, hsum, hab]; norm_num
    have s3 : a ^ 3 + b ^ 3 = 18 := by
      have id : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 + b ^ 2) - (a * b) * (a + b) := by ring
      rw [id, hsum, hab, s2]; norm_num
    have s4 : a ^ 4 + b ^ 4 = 47 := by
      have id : a ^ 4 + b ^ 4 = (a + b) * (a ^ 3 + b ^ 3) - (a * b) * (a ^ 2 + b ^ 2) := by ring
      rw [id, hsum, hab, s3, s2]; norm_num
    have s5 : a ^ 5 + b ^ 5 = 123 := by
      have id : a ^ 5 + b ^ 5 = (a + b) * (a ^ 4 + b ^ 4) - (a * b) * (a ^ 3 + b ^ 3) := by ring
      rw [id, hsum, hab, s4, s3]; norm_num
    have s6 : a ^ 6 + b ^ 6 = 322 := by
      have id : a ^ 6 + b ^ 6 = (a + b) * (a ^ 5 + b ^ 5) - (a * b) * (a ^ 4 + b ^ 4) := by ring
      rw [id, hsum, hab, s5, s4]; norm_num
    have s7 : a ^ 7 + b ^ 7 = 843 := by
      have id : a ^ 7 + b ^ 7 = (a + b) * (a ^ 6 + b ^ 6) - (a * b) * (a ^ 5 + b ^ 5) := by ring
      rw [id, hsum, hab, s6, s5]; norm_num
    have s8 : a ^ 8 + b ^ 8 = 2207 := by
      have id : a ^ 8 + b ^ 8 = (a + b) * (a ^ 7 + b ^ 7) - (a * b) * (a ^ 6 + b ^ 6) := by ring
      rw [id, hsum, hab, s7, s6]; norm_num
    have s9 : a ^ 9 + b ^ 9 = 5778 := by
      have id : a ^ 9 + b ^ 9 = (a + b) * (a ^ 8 + b ^ 8) - (a * b) * (a ^ 7 + b ^ 7) := by ring
      rw [id, hsum, hab, s8, s7]; norm_num
    exact s9
  set t := r ^ ((1 : ℝ) / 3) with ht_def
  have ht_pos : 0 < t := by
    rw [ht_def]
    exact Real.rpow_pos_of_pos h₁ _
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht3 : t ^ 3 = r := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul h₁.le]
    have e : (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [e, Real.rpow_one]
  have hab : t * (1 / t) = 1 := mul_one_div_cancel ht_ne
  have h9 : t ^ 9 + (1 / t) ^ 9 = 5778 := key t (1 / t) h₀ hab
  have e1 : r ^ 3 = t ^ 9 := by
    rw [← ht3, ← pow_mul]
  have e2 : 1 / r ^ 3 = (1 / t) ^ 9 := by
    rw [← ht3, ← pow_mul, div_pow, one_pow]
  rw [e2, e1]
  exact h9
