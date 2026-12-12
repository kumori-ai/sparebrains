import Mathlib

open scoped Nat
open scoped Real

/-- What is the maximum value of $\frac{(2^t-3t)t}{4^t}$ for real values of $t?$

$\textbf{(A)}\ \frac{1}{16} \qquad\textbf{(B)}\ \frac{1}{15} \qquad\textbf{(C)}\ \frac{1}{12} \qquad\textbf{(D)}\ \frac{1}{10} \qquad\textbf{(E)}\ \frac{1}{9}$ -/
theorem amc12b_2020_p22 :
    IsGreatest
      { ((2^t - 3 * t) * t) / (4^t) | (t : ℝ)}
      (1 / 12) := by
  have h4 : ∀ t : ℝ, (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
    intro t
    have e4 : (4 : ℝ) = (2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_num
    calc (4 : ℝ) ^ t = ((2 : ℝ) ^ ((2 : ℕ) : ℝ)) ^ t := by rw [e4]
      _ = (2 : ℝ) ^ (((2 : ℕ) : ℝ) * t) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (t * ((2 : ℕ) : ℝ)) := by
          congr 1
          ring
      _ = ((2 : ℝ) ^ t) ^ ((2 : ℕ) : ℝ) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 : ℝ) ^ t) ^ 2 := by rw [Real.rpow_natCast]
  have key : ∀ t : ℝ,
      ((2 ^ t - 3 * t) * t) / (4 ^ t) = t / (2 ^ t) - 3 * (t / (2 ^ t)) ^ 2 := by
    intro t
    rw [h4 t]
    have hne : ((2 : ℝ) ^ t) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t).ne'
    field_simp [hne]
  have hcont2 : Continuous fun t : ℝ => (2 : ℝ) ^ t := by
    have heq : (fun t : ℝ => (2 : ℝ) ^ t) = fun t => Real.exp (t * Real.log 2) := by
      funext t
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [heq]
    fun_prop
  have hcont : Continuous fun t : ℝ => (2 : ℝ) ^ t - 6 * t :=
    hcont2.sub (by fun_prop)
  obtain ⟨t0, ht0Icc, ht0eq⟩ :
      ∃ t ∈ Set.Icc (4 : ℝ) 6, (2 : ℝ) ^ t - 6 * t = 0 := by
    have hIVT := intermediate_value_Icc (show (4 : ℝ) ≤ (6 : ℝ) by norm_num)
      hcont.continuousOn
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h26 : (2 : ℝ) ^ (6 : ℝ) = 64 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hf4 : (2 : ℝ) ^ (4 : ℝ) - 6 * (4 : ℝ) = -8 := by
      rw [h24]
      norm_num
    have hf6 : (2 : ℝ) ^ (6 : ℝ) - 6 * (6 : ℝ) = 28 := by
      rw [h26]
      norm_num
    have h0mem : (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => (2 : ℝ) ^ t - 6 * t) 4)
        ((fun t : ℝ => (2 : ℝ) ^ t - 6 * t) 6) := by
      refine ⟨?_, ?_⟩
      · show (2 : ℝ) ^ (4 : ℝ) - 6 * 4 ≤ 0
        rw [hf4]
        norm_num
      · show (0 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) - 6 * 6
        rw [hf6]
        norm_num
    exact hIVT h0mem
  have ht0pos : (0 : ℝ) < t0 := by linarith [ht0Icc.1]
  have ht0ne : t0 ≠ 0 := ne_of_gt ht0pos
  have h2t0 : (2 : ℝ) ^ t0 = 6 * t0 := by linarith [ht0eq]
  have hs : t0 / (2 : ℝ) ^ t0 = 1 / 6 := by
    rw [h2t0, div_eq_iff (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) ht0ne)]
    ring
  refine ⟨?_, ?_⟩
  · refine ⟨t0, ?_⟩
    rw [key t0, hs]
    norm_num
  · rintro y ⟨t, rfl⟩
    rw [key t]
    have hnonneg : (0 : ℝ) ≤ 3 * (t / (2 : ℝ) ^ t - 1 / 6) ^ 2 := by positivity
    have hexp : t / (2 : ℝ) ^ t - 3 * (t / (2 : ℝ) ^ t) ^ 2
        = 1 / 12 - 3 * (t / (2 : ℝ) ^ t - 1 / 6) ^ 2 := by ring
    linarith
