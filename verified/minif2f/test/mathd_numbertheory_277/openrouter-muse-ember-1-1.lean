import Mathlib

open scoped Nat
open scoped Real

/--
The greatest common divisor of positive integers $m$ and $n$ is 6. The least common multiple of $m$ and $n$ is 126. What is the least possible value of $m+n$? -/
theorem mathd_numbertheory_277 :
    IsLeast
       {(m + n) | (m : ℕ) (n : ℕ) (h₀ : Nat.gcd m n = 6) (h₁ : Nat.lcm m n = 126)}
      60 := by
  constructor
  · exact ⟨18, 42, by decide, by decide, by norm_num⟩
  · intro x hx
    obtain ⟨m, n, hgcd, hlcm, rfl⟩ := hx
    have h6m : 6 ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
    have h6n : 6 ∣ n := hgcd ▸ Nat.gcd_dvd_right m n
    obtain ⟨a, rfl⟩ := h6m
    obtain ⟨b, rfl⟩ := h6n
    have h := Nat.gcd_mul_lcm (6 * a) (6 * b)
    rw [hgcd, hlcm] at h
    have hprod : (6 * a) * (6 * b) = 756 := h.symm.trans (by norm_num)
    have hab : a * b = 21 := by
      have h36 : 36 * (a * b) = 36 * 21 := by
        calc
          36 * (a * b) = (6 * a) * (6 * b) := by ring
          _ = 756 := hprod
          _ = 36 * 21 := by norm_num
      omega
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp at hab
      · exact h0
    have ha_dvd : a ∣ 21 := ⟨b, hab.symm⟩
    have ha_le : a ≤ 21 := Nat.le_of_dvd (by norm_num) ha_dvd
    interval_cases a <;> omega
