import Mathlib

open scoped Nat
open scoped Real

/--
The greatest common divisor of positive integers $m$ and $n$ is 8. The least common multiple of $m$ and $n$ is 112. What is the least possible value of $m+n$? -/
theorem mathd_numbertheory_711 :
    IsLeast
      { m + n | (m : ℕ) (n : ℕ)
        (h₀ : 0 < m ∧ 0 < n)
        (h₁ : gcd m n = 8)
        (h₂ : lcm m n = 112)}
      72 := by
  refine ⟨⟨16, 56, ⟨by norm_num, by norm_num⟩, by decide, by decide, by norm_num⟩, ?_⟩
  intro s hs
  obtain ⟨m, n, ⟨hm_pos, hn_pos⟩, hgcd, hlcm, rfl⟩ := hs
  have hgcd' : Nat.gcd m n = 8 := hgcd
  have hlcm' : Nat.lcm m n = 112 := hlcm
  have hprod : m * n = 896 := by
    have h := Nat.gcd_mul_lcm m n
    rw [hgcd', hlcm'] at h
    omega
  have h8m : 8 ∣ m := by
    have h := Nat.gcd_dvd_left m n
    rw [hgcd'] at h
    exact h
  have h8n : 8 ∣ n := by
    have h := Nat.gcd_dvd_right m n
    rw [hgcd'] at h
    exact h
  obtain ⟨a, rfl⟩ := h8m
  obtain ⟨b, rfl⟩ := h8n
  have hab : a * b = 14 := by
    have h2 : 64 * (a * b) = 896 := by
      calc 64 * (a * b) = 8 * a * (8 * b) := by ring
      _ = 896 := hprod
    omega
  have ha1 : 1 ≤ a := by omega
  have ha14 : a ≤ 14 := Nat.le_of_dvd (by norm_num) ⟨b, hab.symm⟩
  interval_cases a <;> omega
