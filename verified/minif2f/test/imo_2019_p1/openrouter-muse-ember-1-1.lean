import Mathlib

open scoped Nat
open scoped Real

/--
Let $\mathbb{Z}$ be the set of integers. Determine all functions $f: \mathbb{Z} \rightarrow \mathbb{Z}$ such that, for all integers $a$ and $b$, $$f(2a)+2f(b)=f(f(a+b)).$$
[i]Proposed by Liam Baker, South Africa[/i] -/
theorem imo_2019_p1 (f : ℤ → ℤ) :
    (∀ a b, f (2 * a) + 2 * f b = f (f (a + b))) ↔ ∀ z, f z = 0 ∨ ∃ c, ∀ z, f z = 2 * z + c := by
  constructor
  · intro h
    have h1 : ∀ b, f (f b) = f 0 + 2 * f b := by
      intro b
      have hb := h 0 b
      simp at hb
      exact hb.symm
    have h2 : ∀ a, f (2 * a) = 2 * f a - f 0 := by
      intro a
      have ha := h a 0
      have h1a := h1 a
      simp at ha
      linarith [ha, h1a]
    have hadd : ∀ a b, f (a + b) = f a + f b - f 0 := by
      intro a b
      have hab := h a b
      have h1ab := h1 (a + b)
      have h2a := h2 a
      linarith [hab, h1ab, h2a]
    set c := f 0 with hc_def
    set k := f 1 - c with hk_def
    have hg_add : ∀ a b, (f (a + b) - c) = (f a - c) + (f b - c) := by
      intro a b
      have hab := hadd a b
      linarith [hab]
    have hg_nat : ∀ n : ℕ, f (n : ℤ) - c = (n : ℤ) * k := by
      intro n
      induction n with
      | zero => simp [hc_def]
      | succ n ih =>
        push_cast
        rw [hg_add (↑n) 1, ih, ← hk_def]
        ring
    have hg_neg_nat : ∀ n : ℕ, f (-(n : ℤ)) - c = -((n : ℤ) * k) := by
      intro n
      have hsum := hg_add (-(n : ℤ)) (n : ℤ)
      have hzero : (-(n : ℤ)) + (n : ℤ) = 0 := by ring
      rw [hzero] at hsum
      have hf0c : f 0 - c = 0 := by simp [hc_def]
      rw [hf0c, hg_nat n] at hsum
      linarith [hsum]
    have hf_formula : ∀ z, f z = k * z + c := by
      intro z
      by_cases hz : 0 ≤ z
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n : ℤ) :=
          ⟨z.toNat, (Int.toNat_of_nonneg hz).symm⟩
        calc f (n : ℤ) = (f (n : ℤ) - c) + c := by ring
          _ = (n : ℤ) * k + c := by rw [hg_nat n]
          _ = k * (n : ℤ) + c := by ring
      · push_neg at hz
        obtain ⟨n, hn⟩ : ∃ n : ℕ, -z = (n : ℤ) :=
          ⟨(-z).toNat, (Int.toNat_of_nonneg (by omega : 0 ≤ -z)).symm⟩
        have hz_eq : z = -(n : ℤ) := by
          rw [← hn]
          ring
        rw [hz_eq]
        calc f (-(n : ℤ)) = (f (-(n : ℤ)) - c) + c := by ring
          _ = -((n : ℤ) * k) + c := by rw [hg_neg_nat n]
          _ = k * (-(n : ℤ)) + c := by ring
    have e1 : k * c = 2 * c := by
      have h10 := h1 0
      have hff0 := hf_formula c
      linarith [h10, hff0]
    have e2 : k * (k + c) + c = c + 2 * (k + c) := by
      have h11 := h1 1
      have hf1 : f 1 = k + c := by
        have htmp := hf_formula 1
        simpa using htmp
      have hff1 : f (f 1) = k * (k + c) + c := by
        rw [hf1]
        exact hf_formula (k + c)
      linarith [h11, hff1, hf1]
    have hk_factor : k * (k - 2) = 0 := by
      linear_combination e2 - e1
    have hc_factor : c * (k - 2) = 0 := by
      linear_combination e1
    rcases mul_eq_zero.mp hk_factor with hk0 | hk2
    · rcases mul_eq_zero.mp hc_factor with hc0 | hc2
      · intro z
        left
        have hz := hf_formula z
        rw [hk0, hc0] at hz
        simpa using hz
      · exfalso
        rw [hk0] at hc2
        norm_num at hc2
    · have hk2' : k = 2 := by linarith [hk2]
      intro z
      right
      refine ⟨c, fun z => ?_⟩
      have hz := hf_formula z
      rw [hk2'] at hz
      exact hz
  · intro H a b
    by_cases hex : ∃ c, ∀ z, f z = 2 * z + c
    · obtain ⟨c, hc⟩ := hex
      rw [hc (2 * a), hc b, hc (a + b), hc (2 * (a + b) + c)]
      ring
    · have hf0 : ∀ z, f z = 0 := by
        intro z
        exact (H z).resolve_right hex
      simp [hf0]
