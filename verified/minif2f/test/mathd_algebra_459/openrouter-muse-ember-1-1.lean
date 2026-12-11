import Mathlib

open scoped Nat
open scoped Real

/--
Anna, Bertram, Carli, and David have a competition to see which of them can hold their breath for the longest time period, in minutes. If Bertram, Carli, and David add their times together, the resulting sum is three times the length of time that Anna can hold her breath. Similarly, if Anna, Carli, and David sum their times, the result is four times Bertram's time period, and if Anna, Bertram, and David sum their times, the result is twice Carli's time. Finally, eight times Anna's time plus ten times Bertram's time plus six times Carli's time equals two fifths of an hour. If the length of time that David can hold his breath is expressed in minutes as a simplified fraction, what is the sum of the numerator and the denominator? -/
theorem mathd_algebra_459 (a b c d : ℚ) (h₀ : 3 * a = b + c + d) (h₁ : 4 * b = a + c + d)
    (h₂ : 2 * c = a + b + d) (h₃ : 8 * a + 10 * b + 6 * c = 24) : ↑d.den + d.num = 28 := by
  have hd : d = 13 / 15 := by
    linear_combination (-29 / 90) * h₀ - (49 / 180) * h₁ - (73 / 180) * h₂ + (13 / 360) * h₃
  have key : ∀ n : ℤ, ∀ m : ℕ, Nat.Coprime n.natAbs m → 0 < m →
      n * 15 = 13 * (m : ℤ) → n = 13 ∧ m = 15 := by
    intro n m hcop hm_pos h_eq
    have hn_pos : 0 < n := by omega
    have h_nat : n.natAbs * 15 = 13 * m := by omega
    have hdvd : m ∣ 15 * n.natAbs := ⟨13, by omega⟩
    have hdvd15 : m ∣ 15 := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hm_le : m ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd15
    interval_cases m <;> constructor <;> omega
  rw [hd]
  have h_eq_int : (13 / 15 : ℚ).num * 15 = 13 * ((13 / 15 : ℚ).den : ℤ) := by
    have h := Rat.num_div_den (13 / 15 : ℚ)
    have hden : ((13 / 15 : ℚ).den : ℚ) ≠ 0 := by
      exact_mod_cast (13 / 15 : ℚ).den_nz
    have h15 : (15 : ℚ) ≠ 0 := by norm_num
    rw [div_eq_div_iff hden h15] at h
    exact_mod_cast h
  have hcop := (13 / 15 : ℚ).reduced
  have hpos : 0 < (13 / 15 : ℚ).den := Nat.pos_of_ne_zero (13 / 15 : ℚ).den_nz
  obtain ⟨hnum, hden_eq⟩ := key _ _ hcop hpos h_eq_int
  rw [hnum, hden_eq]
  norm_num
