import Mathlib

open scoped Nat
open scoped Real

/--
Let $f(x)=\cos(a_1+x)+{1\over2}\cos(a_2+x)+{1\over4}\cos(a_3+x)+\ldots+{1\over2^{n-1}}\cos(a_n+x)$, where $a_i$ are real constants and $x$ is a real variable. If $f(x_1)=f(x_2)=0$, prove that $x_1-x_2$ is a multiple of $\pi$. -/
theorem imo_1969_p2 (m n : ℝ) (k : ℕ) (a : ℕ → ℝ) (y : ℝ → ℝ) (h₀ : 0 < k)
    (h₁ : ∀ x, y x = ∑ i ∈ Finset.range k, Real.cos (a i + x) / 2 ^ i) (h₂ : y m = 0)
    (h₃ : y n = 0) : ∃ t : ℤ, m - n = t * π := by
  set C : ℝ := ∑ i ∈ Finset.range k, Real.cos (a i) / 2 ^ i with hC
  set S : ℝ := ∑ i ∈ Finset.range k, Real.sin (a i) / 2 ^ i with hS
  have hy : ∀ x, y x = C * Real.cos x - S * Real.sin x := by
    intro x
    rw [h₁ x, hC, hS, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.cos_add]
    ring
  have hm : C * Real.cos m - S * Real.sin m = 0 := by
    rw [← hy m]
    exact h₂
  have hn : C * Real.cos n - S * Real.sin n = 0 := by
    rw [← hy n]
    exact h₃
  have hgeom : ∀ t : ℕ, ∑ i ∈ Finset.range t, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpos : 0 < C * Real.cos (a 0) + S * Real.sin (a 0) := by
    have hexp : C * Real.cos (a 0) + S * Real.sin (a 0)
        = ∑ i ∈ Finset.range k, Real.cos (a i - a 0) / 2 ^ i := by
      rw [hC, hS, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.cos_sub]
      ring
    rw [hexp]
    have hterm : ∀ i : ℕ, -(1 / 2 : ℝ) ^ (i + 1)
        ≤ Real.cos (a (i + 1) - a 0) / 2 ^ (i + 1) := by
      intro i
      have hcos : (-1 : ℝ) ≤ Real.cos (a (i + 1) - a 0) := Real.neg_one_le_cos _
      have heq : (-(1 / 2 : ℝ) ^ (i + 1)) = (-1) / 2 ^ (i + 1) := by
        simp [neg_div]
      rw [heq]
      gcongr
    have hrest : -1 < ∑ i ∈ Finset.range (k - 1),
        Real.cos (a (i + 1) - a 0) / 2 ^ (i + 1) := by
      have hle := Finset.sum_le_sum (s := Finset.range (k - 1))
        (f := fun i => -(1 / 2 : ℝ) ^ (i + 1))
        (g := fun i => Real.cos (a (i + 1) - a 0) / 2 ^ (i + 1))
        (fun i _ => hterm i)
      rw [Finset.sum_neg_distrib, hgeom (k - 1)] at hle
      have hpow : (0 : ℝ) < (1 / 2) ^ (k - 1) := by positivity
      linarith
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Finset.sum_range_succ']
    simp only [sub_self, Real.cos_zero, pow_zero, div_one]
    linarith
  have hCS : C ≠ 0 ∨ S ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hpos
    simp at hpos
  have keyC : C * Real.sin (m - n)
      = Real.sin m * (C * Real.cos n - S * Real.sin n)
        - Real.sin n * (C * Real.cos m - S * Real.sin m) := by
    rw [Real.sin_sub]
    ring
  rw [hn, hm] at keyC
  have keyC0 : C * Real.sin (m - n) = 0 := by simpa using keyC
  have keyS : S * Real.sin (m - n)
      = Real.cos m * (C * Real.cos n - S * Real.sin n)
        - Real.cos n * (C * Real.cos m - S * Real.sin m) := by
    rw [Real.sin_sub]
    ring
  rw [hn, hm] at keyS
  have keyS0 : S * Real.sin (m - n) = 0 := by simpa using keyS
  have hsin : Real.sin (m - n) = 0 := by
    rcases hCS with hCne | hSne
    · exact (mul_eq_zero.mp keyC0).resolve_left hCne
    · exact (mul_eq_zero.mp keyS0).resolve_left hSne
  obtain ⟨t, ht⟩ := Real.sin_eq_zero_iff.mp hsin
  exact ⟨t, ht.symm⟩
