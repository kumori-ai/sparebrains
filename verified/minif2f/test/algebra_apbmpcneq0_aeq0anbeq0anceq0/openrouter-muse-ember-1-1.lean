import Mathlib

open scoped Nat
open scoped Real

theorem algebra_apbmpcneq0_aeq0anbeq0anceq0 (a b c : ℚ) (m n : ℝ) (h₀ : 0 < m ∧ 0 < n)
    (h₁ : m ^ 3 = 2) (h₂ : n ^ 3 = 4) (h₃ : (a : ℝ) + b * m + c * n = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have cube_ne_two : ∀ r : ℚ, r ^ 3 ≠ 2 := by
    intro r hr
    have hden_pos : 0 < r.den := Rat.den_pos r
    have hden : r.den ≠ 0 := ne_of_gt hden_pos
    have hdenℚ : (r.den : ℚ) ≠ 0 := by exact_mod_cast hden
    have hnum_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hℚ : (r.num : ℚ) ^ 3 = 2 * (r.den : ℚ) ^ 3 := by
      have h1 : ((r.num : ℚ) / (r.den : ℚ)) ^ 3 = 2 := by
        rw [hnum_eq]
        exact hr
      rw [div_pow] at h1
      rw [div_eq_iff (pow_ne_zero 3 hdenℚ)] at h1
      exact h1
    have hℤ : r.num ^ 3 = 2 * (r.den : ℤ) ^ 3 := by exact_mod_cast hℚ
    have hℕ : r.num.natAbs ^ 3 = 2 * r.den ^ 3 := by
      have h := congrArg Int.natAbs hℤ
      simp [Int.natAbs_pow, Int.natAbs_mul] at h
      exact h
    have hfact := congrArg (fun k : ℕ => k.factorization 2) hℕ
    have h2 : (2 : ℕ).factorization 2 = 1 := by
      rw [Nat.Prime.factorization (by norm_num : Nat.Prime 2)]
      simp
    have hQ3ne : r.den ^ 3 ≠ 0 := pow_ne_zero 3 hden
    simp [Nat.factorization_pow,
      Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) hQ3ne, h2] at hfact
    omega
  have hmpos : 0 < m := h₀.1
  have hnpos : 0 < n := h₀.2
  have hnm : n = m ^ 2 := by
    have hcube : n ^ 3 = (m ^ 2) ^ 3 := by
      rw [h₂]
      have h4 : (m ^ 2) ^ 3 = (m ^ 3) ^ 2 := by ring
      rw [h4, h₁]
      norm_num
    have hfact : (n - m ^ 2) * (n ^ 2 + n * m ^ 2 + (m ^ 2) ^ 2) = 0 := by
      have heq : (n - m ^ 2) * (n ^ 2 + n * m ^ 2 + (m ^ 2) ^ 2) = n ^ 3 - (m ^ 2) ^ 3 := by ring
      rw [heq, hcube]
      simp
    have hpos : 0 < n ^ 2 + n * m ^ 2 + (m ^ 2) ^ 2 := by
      have ha : 0 < n ^ 2 := pow_pos hnpos 2
      have hb : 0 ≤ n * m ^ 2 := by positivity
      have hc : 0 ≤ (m ^ 2) ^ 2 := by positivity
      linarith
    have hsub : n - m ^ 2 = 0 := by
      rcases mul_eq_zero.mp hfact with h | h
      · exact h
      · linarith
    exact sub_eq_zero.mp hsub
  have hE1 : (a : ℝ) + (b : ℝ) * m + (c : ℝ) * m ^ 2 = 0 := by
    rw [hnm] at h₃
    exact h₃
  have hE2 : 2 * (c : ℝ) + (a : ℝ) * m + (b : ℝ) * m ^ 2 = 0 := by
    linear_combination m * hE1 - (c : ℝ) * h₁
  have hE3 : 2 * (b : ℝ) + 2 * (c : ℝ) * m + (a : ℝ) * m ^ 2 = 0 := by
    linear_combination m * hE2 - (b : ℝ) * h₁
  have key : ∀ P Q : ℚ, (P : ℝ) + (Q : ℝ) * m = 0 → P = 0 ∧ Q = 0 := by
    intro P Q hPQ
    by_cases hQ : Q = 0
    · subst hQ
      simp only [Rat.cast_zero, zero_mul, add_zero] at hPQ
      exact ⟨by exact_mod_cast hPQ, rfl⟩
    · exfalso
      have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
      have hm_eq : m = -(P : ℝ) / (Q : ℝ) := by
        field_simp
        linarith [hPQ]
      have hcast : (-(P : ℝ) / (Q : ℝ)) ^ 3 = 2 := by
        rw [← hm_eq]
        exact h₁
      have hcube_rat : (-P / Q : ℚ) ^ 3 = 2 := by
        have h2 : (((-P / Q : ℚ) ^ 3 : ℚ) : ℝ) = (2 : ℝ) := by
          push_cast
          exact hcast
        exact_mod_cast h2
      exact cube_ne_two _ hcube_rat
  have hA_real : (a : ℝ) ^ 2 - 2 * (b : ℝ) * (c : ℝ)
      + ((a : ℝ) * (b : ℝ) - 2 * (c : ℝ) ^ 2) * m = 0 := by
    linear_combination (a : ℝ) * hE1 - (c : ℝ) * hE3
  have hA : ((a ^ 2 - 2 * b * c : ℚ) : ℝ) + ((a * b - 2 * c ^ 2 : ℚ) : ℝ) * m = 0 := by
    push_cast
    linear_combination hA_real
  have hB_real : (a : ℝ) * (b : ℝ) - 2 * (c : ℝ) ^ 2
      + ((b : ℝ) ^ 2 - (a : ℝ) * (c : ℝ)) * m = 0 := by
    linear_combination (b : ℝ) * hE1 - (c : ℝ) * hE2
  have hB : ((a * b - 2 * c ^ 2 : ℚ) : ℝ) + ((b ^ 2 - a * c : ℚ) : ℝ) * m = 0 := by
    push_cast
    linear_combination hB_real
  obtain ⟨hA1, hA2⟩ := key _ _ hA
  obtain ⟨hB1, hB2⟩ := key _ _ hB
  have e1 : a ^ 2 = 2 * b * c := by linear_combination hA1
  have e2 : a * b = 2 * c ^ 2 := by linear_combination hA2
  have e3 : b ^ 2 = a * c := by linear_combination hB2
  have ha3 : a ^ 3 = 2 * b ^ 3 := by
    calc a ^ 3 = a * a ^ 2 := by ring
      _ = a * (2 * b * c) := by rw [e1]
      _ = 2 * b * (a * c) := by ring
      _ = 2 * b * b ^ 2 := by rw [← e3]
      _ = 2 * b ^ 3 := by ring
  have hb0 : b = 0 := by
    by_contra hb
    have hrat : (a / b) ^ 3 = 2 := by
      rw [div_pow, ha3]
      field_simp
    exact cube_ne_two _ hrat
  have ha0 : a = 0 := by
    have h : a ^ 2 = 0 := by
      rw [e1, hb0]
      simp
    simpa using h
  have hc0 : c = 0 := by
    have h : (2 : ℚ) * c ^ 2 = 0 := by
      rw [← e2, ha0, hb0]
      simp
    have h2 : c ^ 2 = 0 := by linarith [h]
    simpa using h2
  exact ⟨ha0, hb0, hc0⟩
