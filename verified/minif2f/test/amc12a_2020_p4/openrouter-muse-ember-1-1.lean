import Mathlib

open scoped Nat
open scoped Real

/--
How many $4$-digit positive integers (that is, integers between $1000$ and $9999$, inclusive) having only even digits are divisible by $5?$

$\textbf{(A) } 80 \qquad \textbf{(B) } 100 \qquad \textbf{(C) } 125 \qquad \textbf{(D) } 200 \qquad \textbf{(E) } 500$ -/
theorem amc12a_2020_p4 (S : Finset ℕ)
    (h₀ : ∀ n : ℕ, n ∈ S ↔ 1000 ≤ n ∧ n ≤ 9999 ∧ (∀ d : ℕ, d ∈ Nat.digits 10 n → Even d) ∧ 5 ∣ n) :
    S.card = 100 := by
  have hdigits : ∀ n : ℕ, 1000 ≤ n → n ≤ 9999 →
      Nat.digits 10 n = [n % 10, (n / 10) % 10, (n / 100) % 10, n / 1000] := by
    intro n hlo hhi
    have h1 : 0 < n := by omega
    have h2 : 0 < n / 10 := by omega
    have h3 : 0 < n / 100 := by omega
    have h4 : 0 < n / 1000 := by omega
    have h5 : n / 1000 < 10 := by omega
    have e1 : n / 10 / 10 = n / 100 := by
      rw [Nat.div_div_eq_div_mul]
    have e2 : n / 100 / 10 = n / 1000 := by
      rw [Nat.div_div_eq_div_mul]
    have e3 : n / 1000 / 10 = 0 := by omega
    have e4 : (n / 1000) % 10 = n / 1000 := Nat.mod_eq_of_lt h5
    rw [Nat.digits_def' (by norm_num : 1 < 10) h1,
      Nat.digits_def' (by norm_num : 1 < 10) h2, e1,
      Nat.digits_def' (by norm_num : 1 < 10) h3, e2,
      Nat.digits_def' (by norm_num : 1 < 10) h4, e3, e4]
    simp [Nat.digits_zero]
  have hS : S = Finset.univ.image
      (fun p : Fin 4 × Fin 5 × Fin 5 =>
        (2 * p.1.val + 2) * 1000 + (2 * p.2.1.val) * 100 + (2 * p.2.2.val) * 10) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [h₀ n]
    constructor
    · intro hn
      obtain ⟨hlo, hhi, hdig, h5dvd⟩ := hn
      rw [hdigits n hlo hhi] at hdig
      have hd : Even (n % 10) := hdig _ (by simp)
      have hc : Even ((n / 10) % 10) := hdig _ (by simp)
      have hb : Even ((n / 100) % 10) := hdig _ (by simp)
      have ha : Even (n / 1000) := hdig _ (by simp)
      have hd0 : n % 10 = 0 := by
        obtain ⟨k, hk⟩ := hd
        obtain ⟨m, hm⟩ := h5dvd
        omega
      have hb9 : (n / 100) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have hc9 : (n / 10) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      refine ⟨(⟨n / 1000 / 2 - 1, by omega⟩, ⟨(n / 100) % 10 / 2, by omega⟩,
        ⟨(n / 10) % 10 / 2, by omega⟩), ?_⟩
      dsimp only
      obtain ⟨ka, hka⟩ := ha
      obtain ⟨kb, hkb⟩ := hb
      obtain ⟨kc, hkc⟩ := hc
      omega
    · intro hn
      obtain ⟨p, hp⟩ := hn
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ := p
      dsimp only at hp
      have hlo : 1000 ≤ n := by omega
      have hhi : n ≤ 9999 := by omega
      refine ⟨hlo, hhi, ?_, ?_⟩
      · intro d hdmem
        rw [hdigits n hlo hhi] at hdmem
        have e_d : n % 10 = 0 := by omega
        have e_c : (n / 10) % 10 = 2 * k := by omega
        have e_b : (n / 100) % 10 = 2 * j := by omega
        have e_a : n / 1000 = 2 * i + 2 := by omega
        rw [e_d, e_c, e_b, e_a] at hdmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hdmem
        rcases hdmem with rfl | rfl | rfl | rfl
        · exact ⟨0, by ring⟩
        · exact ⟨k, by ring⟩
        · exact ⟨j, by ring⟩
        · exact ⟨i + 1, by ring⟩
      · refine ⟨(2 * i + 2) * 200 + (2 * j) * 20 + (2 * k) * 2, ?_⟩
        omega
  rw [hS, Finset.card_image_of_injective]
  · simp [Finset.card_univ, Fintype.card_prod]
  · intro p q hpq
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ := p
    obtain ⟨⟨i', hi'⟩, ⟨j', hj'⟩, ⟨k', hk'⟩⟩ := q
    dsimp only at hpq
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨by omega, by omega, by omega⟩
