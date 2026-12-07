import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_exk2powkeqapb2mulbpa2_aeq1 (a b : ℕ) (h₀ : 0 < a ∧ 0 < b)
    (h₁ : ∃ k > 0, 2 ^ k = (a + b ^ 2) * (b + a ^ 2)) : a = 1 := by
  have key : ∀ x y m : ℕ, 0 < x → 0 < y → x + y ^ 2 = 2 ^ m →
      2 ^ m ∣ y + x ^ 2 → x = 1 ∧ y = 1 := by
    intro x y m hx hy hm hdiv
    have hZ : (2 : ℤ) ^ m ∣ (x : ℤ) ^ 4 + (x : ℤ) := by
      obtain ⟨t, ht⟩ := hdiv
      have hm' : (x : ℤ) + (y : ℤ) ^ 2 = 2 ^ m := by exact_mod_cast hm
      have ht' : (y : ℤ) + (x : ℤ) ^ 2 = 2 ^ m * t := by exact_mod_cast ht
      exact ⟨((x : ℤ) ^ 2 - y) * t + 1, by linear_combination hm' + ((x : ℤ) ^ 2 - y) * ht'⟩
    have hN : 2 ^ m ∣ x ^ 4 + x := by exact_mod_cast hZ
    have hy1 : y = 1 := by
      rcases Nat.even_or_odd x with ⟨c, hc⟩ | ⟨c, hc⟩
      · exfalso
        have e : x ^ 4 + x = x * (8 * c ^ 3 + 1) := by rw [hc]; ring
        rw [e] at hN
        have hcop : Nat.Coprime (2 ^ m) (8 * c ^ 3 + 1) := by
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          omega
        have hdvd : 2 ^ m ∣ x := Nat.Coprime.dvd_of_dvd_mul_right hcop hN
        have hle : 2 ^ m ≤ x := Nat.le_of_dvd hx hdvd
        have hy2 : 0 < y ^ 2 := pow_pos hy 2
        linarith
      · rw [hc] at hN
        have e : (2 * c + 1) ^ 4 + (2 * c + 1) =
            (2 * c + 1 + 1) * (8 * c ^ 3 + 8 * c ^ 2 + 4 * c + 1) := by ring
        rw [e] at hN
        have hcop : Nat.Coprime (2 ^ m) (8 * c ^ 3 + 8 * c ^ 2 + 4 * c + 1) := by
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          omega
        have hdvd : 2 ^ m ∣ 2 * c + 1 + 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop hN
        have hle : 2 ^ m ≤ 2 * c + 1 + 1 := Nat.le_of_dvd (by omega) hdvd
        rw [hc] at hm
        have hy2 : y ^ 2 ≤ 1 := by linarith
        have hy3 : y ≤ 1 := by nlinarith
        omega
    subst hy1
    have hm' : x + 1 = 2 ^ m := by
      rw [one_pow] at hm
      exact hm
    have hd : x + 1 ∣ 1 + x ^ 2 := by
      rw [hm']
      exact hdiv
    obtain ⟨k, hk⟩ := hd
    have hx1 : x = 1 := by
      rcases Nat.lt_or_ge k x with h | h
      · exfalso
        nlinarith [Nat.mul_le_mul (le_refl (x + 1)) (by omega : k + 1 ≤ x)]
      · have hx2 : x ≤ 1 := by nlinarith [Nat.mul_le_mul (le_refl (x + 1)) h]
        omega
    exact ⟨hx1, rfl⟩
  obtain ⟨ha, hb⟩ := h₀
  obtain ⟨k, _, hk⟩ := h₁
  have hA : a + b ^ 2 ∣ 2 ^ k := ⟨b + a ^ 2, hk⟩
  have hB : b + a ^ 2 ∣ 2 ^ k := ⟨a + b ^ 2, by rw [mul_comm]; exact hk⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hA
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hB
  rcases le_total i j with hij | hij
  · have hdiv : 2 ^ i ∣ b + a ^ 2 := by
      rw [hj]
      exact Nat.pow_dvd_pow 2 hij
    exact (key a b i ha hb hi hdiv).1
  · have hdiv : 2 ^ j ∣ a + b ^ 2 := by
      rw [hi]
      exact Nat.pow_dvd_pow 2 hij
    exact (key b a j hb ha hj hdiv).2
