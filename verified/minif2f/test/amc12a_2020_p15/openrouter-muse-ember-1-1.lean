import Mathlib

open scoped Nat
open scoped Real

/--
In the complex plane, let $A$ be the set of solutions to $z^3 - 8 = 0$ and let $B$ be the set of solutions to $z^3 - 8z^2 - 8z + 64 = 0$. What is the greatest distance between a point of $A$ and a point of $B?$

$\textbf{(A) } 2\sqrt{3} \qquad \textbf{(B) } 6 \qquad \textbf{(C) } 9 \qquad \textbf{(D) } 2\sqrt{21} \qquad \textbf{(E) } 9 + \sqrt{3}$ -/
theorem amc12a_2020_p15 :
    IsGreatest
      { ‖a - b‖ |
        (a : ℂ) (b : ℂ)
        (h₀ : a^3 - 8 = 0)
        (h₁ : b^3 - 8 * b^2 - 8 * b + 64 = 0) } (2 * Real.sqrt 21) := by
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hs2]
  have h21 : (Real.sqrt 21) ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hnormsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  refine ⟨?_, ?_⟩
  · -- Membership: take a = -1 + √3 i and b = 8.
    have ha0cube : (-1 + Real.sqrt 3 * Complex.I : ℂ) ^ 3 - 8 = 0 := by
      apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;>
        nlinarith [hs2, hs3]
    have hb0 : (8 : ℂ) ^ 3 - 8 * (8 : ℂ) ^ 2 - 8 * 8 + 64 = 0 := by norm_num
    have hnorm_eq : ‖(-1 + Real.sqrt 3 * Complex.I : ℂ) - 8‖ = 2 * Real.sqrt 21 := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Real.sqrt 21 by positivity)]
      congr 1
      rw [hnormsq]
      simp
      nlinarith [hs2, h21]
    exact ⟨-1 + Real.sqrt 3 * Complex.I, 8, ha0cube, hb0, hnorm_eq⟩
  · -- Upper bound.
    intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    have ha3 : a ^ 3 = 8 := eq_of_sub_eq_zero ha
    have hnorm_a_pow : ‖a‖ ^ 3 = 8 := by
      have h := congrArg (fun z : ℂ => ‖z‖) ha3
      simp [norm_pow] at h
      exact h
    have ha_norm : ‖a‖ = 2 := by
      have hfact : (‖a‖ - 2) * (‖a‖ ^ 2 + 2 * ‖a‖ + 4) = 0 := by
        have h : (‖a‖ - 2) * (‖a‖ ^ 2 + 2 * ‖a‖ + 4) = ‖a‖ ^ 3 - 8 := by ring
        rw [h, hnorm_a_pow]
        norm_num
      rcases mul_eq_zero.mp hfact with h | h
      · linarith
      · have hpos : 0 < ‖a‖ ^ 2 + 2 * ‖a‖ + 4 := by
          nlinarith [norm_nonneg a, sq_nonneg ‖a‖]
        linarith
    have ha_re_im_sq : a.re ^ 2 + a.im ^ 2 = 4 := by
      have h := hnormsq a
      rw [ha_norm] at h
      nlinarith [h]
    -- Characterise a.
    have hfact_a : (a - 2) * (a ^ 2 + 2 * a + 4) = 0 := by
      have h : (a - 2) * (a ^ 2 + 2 * a + 4) = a ^ 3 - 8 := by ring
      rw [h]
      exact ha
    have ha_cases : a.re = 2 ∨ a.re = -1 := by
      rcases mul_eq_zero.mp hfact_a with h2 | hquad
      · left
        have : a = 2 := eq_of_sub_eq_zero h2
        rw [this]
        simp
      · right
        have hre : a.re ^ 2 - a.im ^ 2 + 2 * a.re + 4 = 0 := by
          have h := congrArg Complex.re hquad
          simp [pow_two] at h
          nlinarith [h]
        have him : 2 * a.re * a.im + 2 * a.im = 0 := by
          have h := congrArg Complex.im hquad
          simp [pow_two] at h
          nlinarith [h]
        have him_ne : a.im ≠ 0 := by
          intro him0
          rw [him0] at hre ha_re_im_sq
          simp at ha_re_im_sq
          nlinarith [hre, ha_re_im_sq]
        have hfact : (a.re + 1) * a.im = 0 := by
          nlinarith [him]
        rcases mul_eq_zero.mp hfact with h | h
        · linarith
        · exact absurd h him_ne
    -- Characterise b.
    have hfact_b : (b - 8) * (b ^ 2 - 8) = 0 := by
      have h : (b - 8) * (b ^ 2 - 8) = b ^ 3 - 8 * b ^ 2 - 8 * b + 64 := by ring
      rw [h]
      exact hb
    have hb_im0 : b.im = 0 := by
      rcases mul_eq_zero.mp hfact_b with h8 | hsq
      · have : b = 8 := eq_of_sub_eq_zero h8
        rw [this]
        simp
      · have hb2 : b ^ 2 = 8 := eq_of_sub_eq_zero hsq
        have hre : b.re ^ 2 - b.im ^ 2 = 8 := by
          have h := congrArg Complex.re hb2
          simp [pow_two] at h
          nlinarith [h]
        have him : 2 * b.re * b.im = 0 := by
          have h := congrArg Complex.im hb2
          simp [pow_two] at h
          nlinarith [h]
        have hfact : b.re * b.im = 0 := by nlinarith [him]
        rcases mul_eq_zero.mp hfact with hre0 | him0
        · rw [hre0] at hre
          simp at hre
          nlinarith [hre, sq_nonneg b.im]
        · exact him0
    have hb_cases : b.re = 8 ∨ b.re ^ 2 = 8 := by
      rcases mul_eq_zero.mp hfact_b with h8 | hsq
      · left
        have : b = 8 := eq_of_sub_eq_zero h8
        rw [this]
        simp
      · right
        have hb2 : b ^ 2 = 8 := eq_of_sub_eq_zero hsq
        have hre : b.re ^ 2 - b.im ^ 2 = 8 := by
          have h := congrArg Complex.re hb2
          simp [pow_two] at h
          nlinarith [h]
        rw [hb_im0] at hre
        simp at hre
        nlinarith [hre]
    -- Compute the squared distance.
    have hdist_sq : ‖a - b‖ ^ 2 = 4 + b.re ^ 2 - 2 * a.re * b.re := by
      rw [hnormsq]
      simp [hb_im0]
      linear_combination ha_re_im_sq
    have hR : (2 * Real.sqrt 21) ^ 2 = 84 := by
      rw [mul_pow, h21]
      norm_num
    have hle_sq : ‖a - b‖ ^ 2 ≤ (2 * Real.sqrt 21) ^ 2 := by
      rw [hdist_sq, hR]
      rcases ha_cases with hx | hx <;> rcases hb_cases with hb8 | hbsq
      · rw [hx, hb8]; norm_num
      · rw [hx]; nlinarith [hbsq, sq_nonneg (b.re + 18)]
      · rw [hx, hb8]; norm_num
      · rw [hx]; nlinarith [hbsq, sq_nonneg (b.re - 36)]
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Real.sqrt 21 by positivity)]
    exact Real.sqrt_le_sqrt hle_sq
