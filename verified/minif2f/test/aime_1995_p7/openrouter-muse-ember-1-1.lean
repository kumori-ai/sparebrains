import Mathlib

open scoped Nat
open scoped Real

/--
Given that $(1+\sin t)(1+\cos t)=5/4$ and \[ (1-\sin t)(1-\cos t)=\frac mn-\sqrt{k}, \] where $k, m,$ and $n$ are positive integers with $m$ and $n$ relatively prime, find $k+m+n.$ -/
theorem aime_1995_p7 (k m n : ℕ) (t : ℝ) (h₀ : 0 < k ∧ 0 < m ∧ 0 < n) (h₁ : Nat.gcd m n = 1)
    (h₂ : (1 + Real.sin t) * (1 + Real.cos t) = 5 / 4)
    (h₃ : (1 - Real.sin t) * (1 - Real.cos t) = m / n - Real.sqrt k) : k + m + n = 27 := by
  obtain ⟨hkpos, hmpos, hnpos⟩ := h₀
  set s := Real.sin t with hs_def
  set c := Real.cos t with hc_def
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hexp2 : (1 + s) * (1 + c) = 1 + (s + c) + s * c := by ring
  rw [hexp2] at h₂
  have hpq : (s + c) + s * c = 1 / 4 := by linarith
  have hqc : s * c = 1 / 4 - (s + c) := by linarith
  have hpsq : (s + c) ^ 2 = 1 + 2 * (s * c) := by
    have h : (s + c) ^ 2 = s ^ 2 + c ^ 2 + 2 * (s * c) := by ring
    rw [h, hsc]
  have hsqp : ((s + c) + 1) ^ 2 = 5 / 2 := by
    have h : ((s + c) + 1) ^ 2 = (s + c) ^ 2 + 2 * (s + c) + 1 := by ring
    rw [h, hpsq, hqc]
    ring
  set a := Real.sqrt (5 / 2) with ha_def
  have ha2 : a ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hfact : ((s + c) + 1 - a) * ((s + c) + 1 + a) = 0 := by
    have h : ((s + c) + 1 - a) * ((s + c) + 1 + a) = ((s + c) + 1) ^ 2 - a ^ 2 := by ring
    rw [h, hsqp, ha2]
    norm_num
  rcases mul_eq_zero.mp hfact with hcase | hcase
  · have hp_eq : s + c = a - 1 := by linarith
    have h2a_sq : (2 * a) ^ 2 = 10 := by
      have h : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
      rw [h, ha2]
      norm_num
    have h2a_eq : 2 * a = Real.sqrt 10 := by
      have heq : Real.sqrt 10 = Real.sqrt ((2 * a) ^ 2) := by rw [h2a_sq]
      rw [Real.sqrt_sq_eq_abs] at heq
      have hnonneg : 0 ≤ 2 * a := by linarith [ha_pos.le]
      rw [abs_of_nonneg hnonneg] at heq
      exact heq.symm
    have hexp3 : (1 - s) * (1 - c) = 1 - (s + c) + s * c := by ring
    rw [hexp3] at h₃
    have hB : (m : ℝ) / (n : ℝ) - Real.sqrt k = 13 / 4 - Real.sqrt 10 := by
      linarith [h₃, hp_eq, hqc, h2a_eq]
    set r : ℚ := (m : ℚ) / (n : ℚ) - 13 / 4 with hr_def
    have hr_cast : (r : ℝ) = (m : ℝ) / (n : ℝ) - 13 / 4 := by simp [hr_def]
    have hdiff : Real.sqrt k - Real.sqrt 10 = (r : ℝ) := by
      rw [hr_cast]
      linarith [hB]
    have hirr10 : Irrational (Real.sqrt 10) := by
      have hnot : ¬ IsSquare (10 : ℕ) := by
        rintro ⟨r', hr'⟩
        have hr_le : r' ≤ 3 := by
          by_contra h
          push_neg at h
          have hge : 4 * 4 ≤ r' * r' := Nat.mul_le_mul h h
          omega
        have hr_pos : 0 < r' := by
          by_contra h
          push_neg at h
          have hz : r' = 0 := by omega
          subst hz
          norm_num at hr'
        interval_cases r' <;> norm_num at hr'
      have h := irrational_sqrt_natCast_iff.mpr hnot
      have hcast : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
      rw [hcast] at h
      exact h
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_real_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_ne
      have hsqrtk : Real.sqrt k = Real.sqrt 10 + (r : ℝ) := by linarith [hdiff]
      have hsq_eq : (k : ℝ) = 10 + (r : ℝ) ^ 2 + 2 * (r : ℝ) * Real.sqrt 10 := by
        have h1 : (Real.sqrt k) ^ 2 = (Real.sqrt 10 + (r : ℝ)) ^ 2 := by rw [hsqrtk]
        have hk_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        have h10_sq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
        have hexp : (Real.sqrt 10 + (r : ℝ)) ^ 2
            = (Real.sqrt 10) ^ 2 + 2 * (r : ℝ) * Real.sqrt 10 + (r : ℝ) ^ 2 := by ring
        rw [hk_sq, hexp, h10_sq] at h1
        linarith [h1]
      have hmem : Real.sqrt 10 ∈ Set.range ((↑) : ℚ → ℝ) := by
        refine ⟨((k : ℚ) - 10 - r ^ 2) / (2 * r), ?_⟩
        push_cast
        rw [div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr_real_ne)]
        have h := hsq_eq
        ring_nf at h ⊢
        linarith [h]
      exact hirr10 hmem
    have hsqrt_eq : Real.sqrt k = Real.sqrt 10 := by
      have hr_real0 : (r : ℝ) = 0 := by rw [hr0]; simp
      linarith [hdiff, hr_real0]
    have hk_eq : k = 10 := by
      have h1 : (k : ℝ) = 10 := by
        have hk_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
        have h10_sq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
        rw [hsqrt_eq] at hk_sq
        linarith [hk_sq, h10_sq]
      exact_mod_cast h1
    have hmn_rat : (m : ℚ) / (n : ℚ) = 13 / 4 := by
      have hrr : r = 0 := hr0
      rw [hr_def] at hrr
      linarith [hrr]
    have hn_ne_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmn_nat : 4 * m = 13 * n := by
      have hq : (m : ℚ) * 4 = 13 * (n : ℚ) := by
        have h := (div_eq_div_iff hn_ne_q (by norm_num : (4 : ℚ) ≠ 0)).mp hmn_rat
        linarith [h]
      have hnat : m * 4 = 13 * n := by exact_mod_cast hq
      omega
    have h13dvd : 13 ∣ m := by
      have hdvd : 13 ∣ 4 * m := by
        rw [hmn_nat]
        exact ⟨n, by ring⟩
      have hprime : Nat.Prime 13 := by norm_num
      rcases (hprime.dvd_mul.mp hdvd) with h | h
      · exfalso
        exact (by decide : ¬ (13 ∣ 4)) h
      · exact h
    obtain ⟨t', ht'⟩ := h13dvd
    have hn_eq : n = 4 * t' := by omega
    have ht_dvd_m : t' ∣ m := ⟨13, by rw [ht']; ring⟩
    have ht_dvd_n : t' ∣ n := ⟨4, by rw [hn_eq]; ring⟩
    have ht_dvd_gcd : t' ∣ Nat.gcd m n := Nat.dvd_gcd ht_dvd_m ht_dvd_n
    rw [h₁] at ht_dvd_gcd
    have ht1 : t' = 1 := Nat.dvd_one.mp ht_dvd_gcd
    have hm_eq : m = 13 := by omega
    have hn_eq2 : n = 4 := by omega
    omega
  · exfalso
    have hp_eq : s + c = -1 - a := by linarith
    have hp_le : (s + c) ^ 2 ≤ 2 := by
      have hnonneg : 0 ≤ (s - c) ^ 2 := sq_nonneg _
      nlinarith [hsc, hnonneg]
    have hp_sq : (s + c) ^ 2 = 7 / 2 + 2 * a := by
      rw [hp_eq]
      have h : (-1 - a) ^ 2 = 1 + 2 * a + a ^ 2 := by ring
      rw [h, ha2]
      ring
    linarith [hp_le, hp_sq, ha_pos]
