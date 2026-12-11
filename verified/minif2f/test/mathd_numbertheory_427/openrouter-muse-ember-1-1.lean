import Mathlib

open scoped Nat
open scoped Real

/--
If $A$ is the sum of the positive divisors of $500$, what is the sum of the distinct prime divisors of $A$? -/
theorem mathd_numbertheory_427 (a : ℕ) (h₀ : a = ∑ k ∈ Nat.divisors 500, k) :
    ∑ k ∈ Finset.filter (fun x => Nat.Prime x) (Nat.divisors a), k = 25 := by
  have key500 : ∀ x < 501, (x ∣ 500 ↔ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 10 ∨
      x = 20 ∨ x = 25 ∨ x = 50 ∨ x = 100 ∨ x = 125 ∨ x = 250 ∨ x = 500) := by
    set_option maxRecDepth 10000 in
    decide
  have h500 : Nat.divisors 500 = {1, 2, 4, 5, 10, 20, 25, 50, 100, 125, 250, 500} := by
    ext x
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hdvd, -⟩
      have hle : x ≤ 500 := Nat.le_of_dvd (by norm_num) hdvd
      exact (key500 x (by omega)).mp hdvd
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num
  have ha : a = 1092 := by
    rw [h₀, h500]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton]
  rw [ha]
  have eq_of_dvd_prime : ∀ {p q : ℕ}, Nat.Prime p → Nat.Prime q → p ∣ q → p = q := by
    intro p q hp hq hdvd
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · subst h
      exact absurd hp Nat.not_prime_one
    · exact h
  have hfilter : Finset.filter (fun x => Nat.Prime x) (Nat.divisors 1092) =
      {2, 3, 7, 13} := by
    ext x
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, -⟩, hp⟩
      have hfact : (1092 : ℕ) = 2 * 2 * 3 * 7 * 13 := by norm_num
      rw [hfact] at hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · have hx2 : x = 2 := eq_of_dvd_prime hp (by norm_num) h
              simp [hx2]
            · have hx2 : x = 2 := eq_of_dvd_prime hp (by norm_num) h
              simp [hx2]
          · have hx3 : x = 3 := eq_of_dvd_prime hp (by norm_num) h
            simp [hx3]
        · have hx7 : x = 7 := eq_of_dvd_prime hp (by norm_num) h
          simp [hx7]
      · have hx13 : x = 13 := eq_of_dvd_prime hp (by norm_num) h
        simp [hx13]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  rw [hfilter]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton]
