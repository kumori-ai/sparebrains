import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_3pow2pownm1mod2pownp3eq2pownp2 (n : ℕ) (h₀ : 0 < n) :
    (3 ^ 2 ^ n - 1) % 2 ^ (n + 3) = 2 ^ (n + 2) := by
  have key : ∀ n : ℕ, 0 < n → (3 : ℤ) ^ 2 ^ n ≡ 1 + 2 ^ (n + 2) [ZMOD 2 ^ (n + 3)] := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        norm_num [Int.ModEq]
    | succ k hk ih =>
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ih
        have hX : (3 : ℤ) ^ 2 ^ k = 1 + 2 ^ (k + 2) - 2 ^ (k + 3) * t := by
          linear_combination -ht
        have hpow : (3 : ℤ) ^ 2 ^ (k + 1) = ((3 : ℤ) ^ 2 ^ k) ^ 2 := by
          rw [pow_succ, pow_mul]
        have e2 : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by
          rw [pow_add]; ring
        have e3 : (2 : ℤ) ^ (k + 3) = 8 * 2 ^ k := by
          rw [pow_add]; ring
        have e4 : (2 : ℤ) ^ (k + 4) = 16 * 2 ^ k := by
          rw [pow_add]; ring
        show (3 : ℤ) ^ 2 ^ (k + 1) ≡ 1 + 2 ^ (k + 3) [ZMOD 2 ^ (k + 4)]
        refine Int.modEq_iff_dvd.mpr ⟨t - 2 ^ k * (1 - 2 * t) ^ 2, ?_⟩
        rw [hpow, hX, e2, e3, e4]
        ring
  have hint := key n h₀
  have hmodN : 3 ^ 2 ^ n % 2 ^ (n + 3) = (1 + 2 ^ (n + 2)) % 2 ^ (n + 3) := by
    have h := hint
    unfold Int.ModEq at h
    exact_mod_cast h
  have hge : (2 : ℕ) ≤ 2 ^ (n + 2) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have heq : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by
    rw [pow_succ]; ring
  have hlt1 : 1 + 2 ^ (n + 2) < 2 ^ (n + 3) := by omega
  have hlt2 : 2 ^ (n + 2) < 2 ^ (n + 3) := by omega
  have hmod_eq : 3 ^ 2 ^ n % 2 ^ (n + 3) = 1 + 2 ^ (n + 2) := by
    rw [hmodN, Nat.mod_eq_of_lt hlt1]
  have hdecomp := Nat.mod_add_div (3 ^ 2 ^ n) (2 ^ (n + 3))
  rw [hmod_eq] at hdecomp
  have hsub : 3 ^ 2 ^ n - 1 = 2 ^ (n + 2) + 2 ^ (n + 3) * (3 ^ 2 ^ n / 2 ^ (n + 3)) := by
    omega
  rw [hsub, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt2
