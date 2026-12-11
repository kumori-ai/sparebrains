import Mathlib

open scoped Nat
open scoped Real

/-- What is the largest negative integer $x$ satisfying $$24x \equiv 15 \pmod{1199}~?$$ -/
theorem mathd_numbertheory_765 : IsGreatest {x : ℤ | x < 0 ∧ 24 * x % 1199 = 15} (-449) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro x hx
  obtain ⟨hxneg, hxmod⟩ := hx
  have h1 : (24 * (x + 449)) % 1199 = 0 := by
    have heq : 24 * (x + 449) = 24 * x + 10776 := by ring
    rw [heq, Int.add_emod, hxmod]
    norm_num
  have hdiv : (1199 : ℤ) ∣ 24 * (x + 449) := Int.dvd_of_emod_eq_zero h1
  have hdiv2 : (1199 : ℤ) ∣ x + 449 := by
    have heq2 : x + 449 = 50 * (24 * (x + 449)) - 1199 * (x + 449) := by ring
    rw [heq2]
    exact dvd_sub (dvd_mul_of_dvd_right hdiv 50) (dvd_mul_right 1199 (x + 449))
  obtain ⟨k, hk⟩ := hdiv2
  omega
