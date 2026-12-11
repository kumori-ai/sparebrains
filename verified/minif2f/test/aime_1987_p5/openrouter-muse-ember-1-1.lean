import Mathlib

open scoped Nat
open scoped Real

/-- Find $3x^2 y^2$ if $x$ and $y$ are integers such that $y^2 + 3x^2 y^2 = 30x^2 + 517$. -/
theorem aime_1987_p5 (x y : ℤ) (h₀ : y ^ 2 + 3 * (x ^ 2 * y ^ 2) = 30 * x ^ 2 + 517) :
    3 * (x ^ 2 * y ^ 2) = 588 := by
  have hx2 : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by simp [sq_abs]
  have hy2 : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by simp [sq_abs]
  have hnat : y.natAbs ^ 2 + 3 * (x.natAbs ^ 2 * y.natAbs ^ 2)
      = 30 * x.natAbs ^ 2 + 517 := by
    have h1 := h₀
    rw [← hx2, ← hy2] at h1
    exact_mod_cast h1
  have aux : ∀ X Y : ℕ, Y ^ 2 + 3 * (X ^ 2 * Y ^ 2) = 30 * X ^ 2 + 517 →
      3 * (X ^ 2 * Y ^ 2) = 588 := by
    intro X Y hnat
    have hkey : (3 * X ^ 2 + 1) * Y ^ 2 = 30 * X ^ 2 + 517 := by
      have hexp : (3 * X ^ 2 + 1) * Y ^ 2 = Y ^ 2 + 3 * (X ^ 2 * Y ^ 2) := by ring
      rw [hexp, hnat]
    have hY10 : 10 < Y ^ 2 := by
      by_contra h
      have hle10 : Y ^ 2 ≤ 10 := by omega
      have hle : (3 * X ^ 2 + 1) * Y ^ 2 ≤ (3 * X ^ 2 + 1) * 10 :=
        Nat.mul_le_mul (le_refl _) hle10
      rw [hkey] at hle
      have hexp : (3 * X ^ 2 + 1) * 10 = 30 * X ^ 2 + 10 := by ring
      rw [hexp] at hle
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hY10.le
    have hkpos : 1 ≤ k := by omega
    have hdivk : (3 * X ^ 2 + 1) * k = 507 := by
      have hkey' := hkey
      rw [hk] at hkey'
      have hexp1 : (3 * X ^ 2 + 1) * (10 + k)
          = (3 * X ^ 2 + 1) * 10 + (3 * X ^ 2 + 1) * k := by ring
      have hexp2 : (3 * X ^ 2 + 1) * 10 = 30 * X ^ 2 + 10 := by ring
      rw [hexp1, hexp2] at hkey'
      omega
    have hle507 : 3 * X ^ 2 + 1 ≤ 507 := by
      have hle : (3 * X ^ 2 + 1) * 1 ≤ (3 * X ^ 2 + 1) * k :=
        Nat.mul_le_mul (le_refl _) hkpos
      rw [hdivk] at hle
      simpa using hle
    have hk_le : k ≤ 507 := by
      have hle : 1 * k ≤ (3 * X ^ 2 + 1) * k :=
        Nat.mul_le_mul (by omega : 1 ≤ 3 * X ^ 2 + 1) (le_refl k)
      rw [hdivk] at hle
      simpa using hle
    have hYsq_le : Y ^ 2 ≤ 517 := by omega
    have hYle : Y ≤ 22 := by
      by_contra h
      have h23 : 23 ≤ Y := by omega
      have h529 : (23 : ℕ) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left h23 2
      norm_num at h529
      omega
    have hXle : X ≤ 12 := by
      by_contra h
      have h13 : 13 ≤ X := by omega
      have h169 : (13 : ℕ) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left h13 2
      norm_num at h169
      omega
    have hdvd : (3 * X ^ 2 + 1) ∣ (30 * X ^ 2 + 517) := ⟨Y ^ 2, hkey.symm⟩
    interval_cases X <;> norm_num at hdvd <;> interval_cases Y <;> norm_num at hkey <;> norm_num
  have hres := aux x.natAbs y.natAbs hnat
  rw [← hx2, ← hy2]
  exact_mod_cast hres
