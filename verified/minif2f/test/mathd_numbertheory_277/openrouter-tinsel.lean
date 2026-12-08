import Mathlib

open scoped Nat
open scoped Real

/--
The greatest common divisor of positive integers $m$ and $n$ is 6. The least common multiple of $m$ and $n$ is 126. What is the least possible value of $m+n$? -/
theorem mathd_numbertheory_277 :
    IsLeast
       {(m + n) | (m : ℕ) (n : ℕ) (h₀ : Nat.gcd m n = 6) (h₁ : Nat.lcm m n = 126)}
      60 := by
  refine ⟨⟨18, 42, by decide, by decide, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨m, n, h0, h1, rfl⟩ := hx
  have hprod : m * n = 756 := by
    have h := Nat.gcd_mul_lcm m n
    rw [h0, h1] at h
    omega
  have hm6 : 6 ∣ m := by
    have h := Nat.gcd_dvd_left m n
    rw [h0] at h
    exact h
  have hn6 : 6 ∣ n := by
    have h := Nat.gcd_dvd_right m n
    rw [h0] at h
    exact h
  obtain ⟨a, rfl⟩ := hm6
  obtain ⟨b, rfl⟩ := hn6
  have hab : a * b = 21 := by
    have h2 : 36 * (a * b) = 756 := by
      calc 36 * (a * b) = 6 * a * (6 * b) := by ring
      _ = 756 := hprod
    omega
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h
      simp at hab
    · exact h
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      simp at hab
    · exact h
  have ha_ge : 1 ≤ a := ha_pos
  have ha_le : a ≤ 21 := Nat.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
  interval_cases a <;> omega
