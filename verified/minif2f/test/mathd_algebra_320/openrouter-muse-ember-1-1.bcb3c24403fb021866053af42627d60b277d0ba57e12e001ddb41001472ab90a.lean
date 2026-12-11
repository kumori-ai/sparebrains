import Mathlib

open scoped Nat
open scoped Real

/--
Let $x$ be a positive number such that $2x^2 = 4x + 9.$ If $x$ can be written in simplified form as $\dfrac{a + \sqrt{b}}{c}$ such that $a,$ $b,$ and $c$ are positive integers, what is $a + b + c$? -/
theorem mathd_algebra_320 (x : NNReal) (a b c : ℕ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
    (h₁ : 2 * x ^ 2 = 4 * x + 9) (h₂ : x = (a + NNReal.sqrt b) / c)
    (h₃ : (¬∃ n > 1, n ∣ a ∧ n ^ 2 ∣ b ∧ n ∣ c) ∧ ¬IsSquare b) : a + b + c = 26 := by
  obtain ⟨ha, hb, hc⟩ := h₀
  obtain ⟨h_simp, h_nonsq⟩ := h₃
  have h1r : 2 * (x : ℝ) ^ 2 = 4 * (x : ℝ) + 9 := by exact_mod_cast h₁
  have h2r : (x : ℝ) = ((a : ℝ) + Real.sqrt (b : ℝ)) / (c : ℝ) := by
    have h := congrArg (fun y : NNReal => (y : ℝ)) h₂
    simpa using h
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have key : (2 * (a : ℝ) ^ 2 + 2 * (b : ℝ) - 4 * (c : ℝ) * (a : ℝ) - 9 * (c : ℝ) ^ 2)
      + (4 * (a : ℝ) - 4 * (c : ℝ)) * Real.sqrt (b : ℝ) = 0 := by
    have h' : 2 * ((a : ℝ) + Real.sqrt (b : ℝ)) ^ 2
        = 4 * (c : ℝ) * ((a : ℝ) + Real.sqrt (b : ℝ)) + 9 * (c : ℝ) ^ 2 := by
      have h := h1r
      rw [h2r] at h
      field_simp at h
      linear_combination h
    have hs2 : (Real.sqrt (b : ℝ)) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
    linear_combination h' - 2 * hs2
  by_cases hac : a = c
  · subst hac
    have hPnat : 2 * b = 11 * a ^ 2 := by
      have hreal : 2 * (b : ℝ) = 11 * (a : ℝ) ^ 2 := by linear_combination key
      exact_mod_cast hreal
    have hdvd11 : 2 ∣ 11 * a ^ 2 := ⟨b, hPnat.symm⟩
    have hdvd_sq : 2 ∣ a ^ 2 := by
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hdvd11 with h | h
      · norm_num at h
      · exact h
    have hdvd_a : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd_sq
    obtain ⟨t, ht⟩ := hdvd_a
    have hb_eq : b = 22 * t ^ 2 := by
      have h2 : 2 * b = 44 * t ^ 2 := by
        rw [ht] at hPnat
        linear_combination hPnat
      omega
    have ht_pos : 0 < t := by omega
    have ht1 : t = 1 := by
      by_contra hne
      have htgt : 1 < t := by omega
      exact h_simp ⟨t, htgt, ⟨2, by rw [ht]; ring⟩, ⟨22, by rw [hb_eq]; ring⟩,
        ⟨2, by rw [ht]; ring⟩⟩
    subst ht1
    simp at hb_eq
    omega
  · exfalso
    have hQ : (4 * (a : ℝ) - 4 * (c : ℝ)) ≠ 0 := by
      intro hzero
      apply hac
      have hreal : (a : ℝ) = (c : ℝ) := by linarith
      exact_mod_cast hreal
    have hirr : Irrational (Real.sqrt (b : ℝ)) :=
      irrational_sqrt_natCast_iff.mpr h_nonsq
    set q : ℚ := -(2 * (a : ℚ) ^ 2 + 2 * (b : ℚ) - 4 * (c : ℚ) * (a : ℚ) - 9 * (c : ℚ) ^ 2)
      / (4 * (a : ℚ) - 4 * (c : ℚ)) with hq
    have hsrat : Real.sqrt (b : ℝ) = (q : ℝ) := by
      rw [hq]
      push_cast
      rw [eq_div_iff hQ]
      linear_combination key
    exact hirr ⟨q, hsrat.symm⟩
