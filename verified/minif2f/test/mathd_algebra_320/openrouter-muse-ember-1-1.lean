import Mathlib

open scoped Nat
open scoped Real

/--
Let $x$ be a positive number such that $2x^2 = 4x + 9.$ If $x$ can be written in simplified form as $\dfrac{a + \sqrt{b}}{c}$ such that $a,$ $b,$ and $c$ are positive integers, what is $a + b + c$? -/
theorem mathd_algebra_320 (x : NNReal) (a b c : ℕ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c)
    (h₁ : 2 * x ^ 2 = 4 * x + 9) (h₂ : x = (a + NNReal.sqrt b) / c)
    (h₃ : (¬∃ n > 1, n ∣ a ∧ n ^ 2 ∣ b ∧ n ∣ c) ∧ ¬IsSquare b) : a + b + c = 26 := by
  obtain ⟨ha, hb, hc⟩ := h₀
  obtain ⟨hcommon, hnsq⟩ := h₃
  have hxR : (x : ℝ) = ((a : ℝ) + Real.sqrt (b : ℝ)) / (c : ℝ) := by
    have h := congrArg (fun y : NNReal => (y : ℝ)) h₂
    simpa using h
  have h1R : 2 * (x : ℝ) ^ 2 = 4 * (x : ℝ) + 9 := by
    have h := congrArg (fun y : NNReal => (y : ℝ)) h₁
    simpa using h
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hsq : (2 * (x : ℝ) - 2) ^ 2 = 22 := by
    have e : (2 * (x : ℝ) - 2) ^ 2 = 4 * (x : ℝ) ^ 2 - 8 * (x : ℝ) + 4 := by ring
    rw [e]
    linarith
  have hsqrt22_sq : (Real.sqrt 22) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hcases : 2 * (x : ℝ) - 2 = Real.sqrt 22 ∨ 2 * (x : ℝ) - 2 = -Real.sqrt 22 := by
    have h : (2 * (x : ℝ) - 2) ^ 2 = (Real.sqrt 22) ^ 2 := by rw [hsq, hsqrt22_sq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 22 := by
    have h : Real.sqrt 4 < Real.sqrt 22 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rwa [h4] at h
  have hx_eq : (x : ℝ) = (2 + Real.sqrt 22) / 2 := by
    rcases hcases with h | h
    · linarith
    · exfalso
      have hx_nonneg : 0 ≤ (x : ℝ) := by simp
      linarith
  have heq : 2 * ((a : ℝ) + Real.sqrt (b : ℝ)) = (c : ℝ) * (2 + Real.sqrt 22) := by
    have h : ((a : ℝ) + Real.sqrt (b : ℝ)) / (c : ℝ) = (2 + Real.sqrt 22) / 2 := by
      rw [← hxR, hx_eq]
    rw [div_eq_div_iff hcR (by norm_num : (2 : ℝ) ≠ 0)] at h
    linear_combination h
  have hca_real : (c : ℝ) = (a : ℝ) := by
    by_contra hne
    have h2sqrt : 2 * Real.sqrt (b : ℝ) =
        (2 * (c : ℝ) - 2 * (a : ℝ)) + (c : ℝ) * Real.sqrt 22 := by
      linarith [heq]
    have hsq2 : (2 * Real.sqrt (b : ℝ)) ^ 2 =
        ((2 * (c : ℝ) - 2 * (a : ℝ)) + (c : ℝ) * Real.sqrt 22) ^ 2 := by
      rw [h2sqrt]
    have e1 : (2 * Real.sqrt (b : ℝ)) ^ 2 = 4 * (b : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (b : ℝ))]
      ring
    have e2 : ((2 * (c : ℝ) - 2 * (a : ℝ)) + (c : ℝ) * Real.sqrt 22) ^ 2 =
        (2 * (c : ℝ) - 2 * (a : ℝ)) ^ 2 +
          4 * (c : ℝ) * ((c : ℝ) - (a : ℝ)) * Real.sqrt 22 + (c : ℝ) ^ 2 * 22 := by
      have step : ((2 * (c : ℝ) - 2 * (a : ℝ)) + (c : ℝ) * Real.sqrt 22) ^ 2 =
          (2 * (c : ℝ) - 2 * (a : ℝ)) ^ 2 +
            4 * (c : ℝ) * ((c : ℝ) - (a : ℝ)) * Real.sqrt 22 +
            (c : ℝ) ^ 2 * (Real.sqrt 22) ^ 2 := by ring
      rw [step, hsqrt22_sq]
    rw [e1, e2] at hsq2
    have hlin : (4 * (c : ℝ) * ((c : ℝ) - (a : ℝ))) * Real.sqrt 22 =
        4 * (b : ℝ) - (2 * (c : ℝ) - 2 * (a : ℝ)) ^ 2 - (c : ℝ) ^ 2 * 22 := by
      linarith [hsq2]
    have hirr : Irrational (Real.sqrt 22) := by
      have hnsq22 : ¬ IsSquare (22 : ℕ) := by
        rintro ⟨k, hk⟩
        have hk_le : k ≤ 4 := by
          by_contra hgt
          push_neg at hgt
          have hge : 5 * 5 ≤ k * k := Nat.mul_le_mul hgt hgt
          omega
        interval_cases k <;> norm_num at hk
      have h := irrational_sqrt_natCast_iff.mpr hnsq22
      simpa using h
    have hcoeff_ne : (4 * (c : ℝ) * ((c : ℝ) - (a : ℝ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hcR) (sub_ne_zero.mpr hne)
    apply hirr
    refine ⟨(4 * (b : ℚ) - (2 * (c : ℚ) - 2 * (a : ℚ)) ^ 2 - (c : ℚ) ^ 2 * 22) /
      (4 * (c : ℚ) * ((c : ℚ) - (a : ℚ))), ?_⟩
    push_cast
    rw [div_eq_iff hcoeff_ne]
    linear_combination -hlin
  have hca : c = a := by exact_mod_cast hca_real
  have h2sqrt2 : 2 * Real.sqrt (b : ℝ) = (c : ℝ) * Real.sqrt 22 := by
    linarith [heq, hca_real]
  have hsq3 : 4 * (b : ℝ) = (c : ℝ) ^ 2 * 22 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h2sqrt2
    have e1 : (2 * Real.sqrt (b : ℝ)) ^ 2 = 4 * (b : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (b : ℝ))]
      ring
    have e2 : ((c : ℝ) * Real.sqrt 22) ^ 2 = (c : ℝ) ^ 2 * 22 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
    rw [e1, e2] at h
    exact h
  have hnat : 2 * b = 11 * c ^ 2 := by
    have hR : ((2 * b : ℕ) : ℝ) = ((11 * c ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith [hsq3]
    exact_mod_cast hR
  have hc_even : 2 ∣ c := by
    have hdiv : 2 ∣ 11 * c ^ 2 := by
      have h : 2 ∣ 2 * b := dvd_mul_right 2 b
      rwa [hnat] at h
    rcases (Nat.prime_two.dvd_mul).mp hdiv with h | h
    · norm_num at h
    · have h2 : 2 ∣ c * c := by rwa [pow_two] at h
      rcases (Nat.prime_two.dvd_mul).mp h2 with h3 | h3
      · exact h3
      · exact h3
  obtain ⟨k, hk⟩ := hc_even
  have hk_pos : 0 < k := by omega
  have ha_eq : a = 2 * k := by
    rw [← hca]
    exact hk
  have hb_eq : b = 22 * k ^ 2 := by
    rw [hk] at hnat
    have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [e] at hnat
    omega
  have hk_eq_one : k = 1 := by
    by_contra hne1
    have hk_gt : k > 1 := by omega
    apply hcommon
    refine ⟨k, hk_gt, ?_, ?_, ?_⟩
    · rw [ha_eq]
      exact ⟨2, by ring⟩
    · rw [hb_eq]
      exact ⟨22, by ring⟩
    · rw [hk]
      exact ⟨2, by ring⟩
  have ha2 : a = 2 := by rw [ha_eq, hk_eq_one]
  have hb2 : b = 22 := by rw [hb_eq, hk_eq_one]; norm_num
  have hc2 : c = 2 := by rw [hk, hk_eq_one]
  rw [ha2, hb2, hc2]
