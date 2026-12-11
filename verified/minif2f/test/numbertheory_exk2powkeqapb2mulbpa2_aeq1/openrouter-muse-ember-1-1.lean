import Mathlib

open scoped Nat
open scoped Real

theorem numbertheory_exk2powkeqapb2mulbpa2_aeq1 (a b : ℕ) (h₀ : 0 < a ∧ 0 < b)
    (h₁ : ∃ k > 0, 2 ^ k = (a + b ^ 2) * (b + a ^ 2)) : a = 1 := by
  obtain ⟨k, _hk_pos, hk_eq⟩ := h₁
  have ha_pos : 0 < a := h₀.1
  have hb_pos : 0 < b := h₀.2
  have hb2pos : 0 < b ^ 2 := pow_pos hb_pos 2
  have ha2pos : 0 < a ^ 2 := pow_pos ha_pos 2
  -- Each factor is a power of two.
  have hdvd1 : a + b ^ 2 ∣ 2 ^ k := ⟨b + a ^ 2, hk_eq⟩
  have hdvd2 : b + a ^ 2 ∣ 2 ^ k := ⟨a + b ^ 2, by rw [hk_eq]; ring⟩
  obtain ⟨m, _hm_le, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨n, _hn_le, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp at hm
      omega
    · exact h
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hn
      omega
    · exact h
  have heven_pow_of_pos : ∀ {t : ℕ}, 0 < t → Even (2 ^ t) := by
    intro t ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact ⟨2 ^ t', by rw [pow_succ]; ring⟩
  -- Key cancellation lemma: if `d * x + 2^m = 2^m * Y` with `x` odd, then `2^m ∣ d`.
  have key : ∀ m d x Y : ℕ, Odd x → d * x + 2 ^ m = 2 ^ m * Y → 2 ^ m ∣ d := by
    intro m
    induction m with
    | zero =>
        intro d x Y _ _
        simp
    | succ m ih =>
        intro d x Y hx h
        have heven_pow : Even (2 ^ (m + 1)) := ⟨2 ^ m, by rw [pow_succ]; ring⟩
        have heven_sum : Even (d * x + 2 ^ (m + 1)) := by
          rw [h]
          exact heven_pow.mul_right Y
        have heven_dx : Even (d * x) := (Nat.even_add.mp heven_sum).mpr heven_pow
        have hd_even : Even d := by
          rcases Nat.even_mul.mp heven_dx with h1 | h1
          · exact h1
          · exact absurd h1 (Nat.not_even_iff_odd.mpr hx)
        obtain ⟨d', hd'⟩ := hd_even
        have hd2 : d = 2 * d' := by omega
        have hcancel : d' * x + 2 ^ m = 2 ^ m * Y := by
          apply Nat.mul_left_cancel (show 0 < 2 by norm_num)
          calc 2 * (d' * x + 2 ^ m) = d * x + 2 ^ (m + 1) := by
                rw [hd2, pow_succ]; ring
            _ = 2 ^ (m + 1) * Y := h
            _ = 2 * (2 ^ m * Y) := by rw [pow_succ]; ring
        obtain ⟨c, hc⟩ := ih d' x Y hx hcancel
        exact ⟨c, by rw [hd2, hc, pow_succ]; ring⟩
  -- If `b < a` and `a + b - 1` is odd, the two equations are impossible.
  have aux : ∀ a b m n : ℕ, 0 < b → b < a → a + b ^ 2 = 2 ^ m → b + a ^ 2 = 2 ^ n →
      Odd (a + b - 1) → False := by
    intro a b m n hb hab hm hn hodd
    obtain ⟨e, rfl⟩ : ∃ e, a = b + e + 1 := ⟨a - b - 1, by omega⟩
    have hodd' : Odd (2 * b + e) := by
      have heq : b + e + 1 + b - 1 = 2 * b + e := by omega
      rwa [heq] at hodd
    have hident : b + (b + e + 1) ^ 2 = ((b + e + 1) + b ^ 2) + (e + 1) * (2 * b + e) := by
      ring
    have hpos_factor : 0 < (e + 1) * (2 * b + e) :=
      Nat.mul_pos (by omega) (by omega)
    have hlt_pow : 2 ^ m < 2 ^ n := by
      rw [← hm, ← hn]
      omega
    have hmn : m < n := by
      by_contra hcon
      have hcon' : n ≤ m := Nat.le_of_not_gt hcon
      have hle : 2 ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hcon'
      omega
    obtain ⟨t, ht⟩ : ∃ t, n = m + (t + 1) := ⟨n - m - 1, by omega⟩
    have heq : (e + 1) * (2 * b + e) + 2 ^ m = 2 ^ m * 2 ^ (t + 1) := by
      have h1 : (e + 1) * (2 * b + e) + 2 ^ m = b + (b + e + 1) ^ 2 := by
        rw [hident, hm]; ring
      rw [h1, hn, ht, pow_add]
    have hdvd : 2 ^ m ∣ (e + 1) := key m (e + 1) (2 * b + e) (2 ^ (t + 1)) hodd' heq
    have hle : 2 ^ m ≤ e + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlt2 : e + 1 < 2 ^ m := by
      rw [← hm]
      omega
    omega
  -- `a` and `b` have the same parity; otherwise `a + b^2` is an odd power of two greater than `1`.
  have hsum_even : Even (a + b) := by
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · exact ha.add hb
    · exfalso
      have hodd1 : Odd (a + b ^ 2) := ha.add_odd hb.pow
      rw [hm] at hodd1
      obtain ⟨u, hu⟩ := hodd1
      obtain ⟨v, hv⟩ := heven_pow_of_pos hm_pos
      omega
    · exfalso
      have hodd2 : Odd (b + a ^ 2) := hb.add_odd ha.pow
      rw [hn] at hodd2
      obtain ⟨u, hu⟩ := hodd2
      obtain ⟨v, hv⟩ := heven_pow_of_pos hn_pos
      omega
    · exact ha.add_odd hb
  have hodd_sum : Odd (a + b - 1) := by
    obtain ⟨r, hr⟩ := hsum_even
    exact ⟨r - 1, by omega⟩
  have hodd_sum_swap : Odd (b + a - 1) := by
    rw [Nat.add_comm b a]
    exact hodd_sum
  -- Hence `a = b`.
  have hab_eq : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      exact aux b a n m ha_pos hlt hn hm hodd_sum_swap
    · exact heq
    · exfalso
      exact aux a b m n hb_pos hgt hm hn hodd_sum
  rw [← hab_eq] at hm
  -- Now `a + a^2 = 2^m`, and one of `a`, `a+1` is odd, forcing `a = 1`.
  rcases Nat.even_or_odd a with ha | ha
  · exfalso
    have hdvd : a + 1 ∣ 2 ^ m := ⟨a, by rw [← hm]; ring⟩
    obtain ⟨t, _ht_le, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hodd : Odd (a + 1) := ha.add_odd odd_one
    rw [ht] at hodd
    rcases t with _ | t
    · simp at ht
      omega
    · obtain ⟨u, hu⟩ := hodd
      obtain ⟨v, hv⟩ := heven_pow_of_pos (show 0 < t + 1 by omega)
      omega
  · have hdvd : a ∣ 2 ^ m := ⟨a + 1, by rw [← hm]; ring⟩
    obtain ⟨t, _ht_le, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rw [ht] at ha
    rcases t with _ | t
    · simp at ht
      exact ht
    · exfalso
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := heven_pow_of_pos (show 0 < t + 1 by omega)
      omega
