import Mathlib

open Finset

/-- Mathematics in Lean, Chapter 6 §2 (Counting Arguments), exercise 3. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c06_s02_ex03 {n : ℕ} (A : Finset ℕ)
    (hA : #(A) = n + 1)
    (hA' : A ⊆ range (2 * n)) :
    ∃ m ∈ A, ∃ k ∈ A, Nat.Coprime m k := by
  have hcard : #(range n) < #A := by
    rw [Finset.card_range, hA]
    exact Nat.lt_succ_self n
  have hmaps : Set.MapsTo (fun x : ℕ => x / 2) ↑A ↑(range n) := by
    intro x hx
    have hxA : x ∈ A := Finset.mem_coe.mp hx
    have hxlt : x < 2 * n := by
      have hx2 := hA' hxA
      simpa using hx2
    have hmem : x / 2 ∈ range n := by
      rw [Finset.mem_range]
      omega
    exact Finset.mem_coe.mpr hmem
  obtain ⟨m, hmA, k, hkA, hmk, hdiv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hdiv' : m / 2 = k / 2 := hdiv
  obtain ⟨i, hi⟩ : ∃ i, m / 2 = i := ⟨m / 2, rfl⟩
  have hm_cases : m = 2 * i ∨ m = 2 * i + 1 := by omega
  have hk_cases : k = 2 * i ∨ k = 2 * i + 1 := by omega
  have hcop : Nat.Coprime (2 * i) (2 * i + 1) := by
    have hdvd : Nat.gcd (2 * i) (2 * i + 1) ∣ 1 := by
      have h1 := Nat.gcd_dvd_left (2 * i) (2 * i + 1)
      have h2 := Nat.gcd_dvd_right (2 * i) (2 * i + 1)
      have h3 : Nat.gcd (2 * i) (2 * i + 1) ∣ (2 * i + 1) - 2 * i := by
        apply Nat.dvd_sub <;> first | assumption | omega
      have h4 : 2 * i + 1 - 2 * i = 1 := by omega
      rwa [h4] at h3
    exact Nat.dvd_one.mp hdvd
  rcases hm_cases with rfl | rfl <;> rcases hk_cases with rfl | rfl
  · exfalso
    exact hmk rfl
  · exact ⟨2 * i, hmA, 2 * i + 1, hkA, hcop⟩
  · exact ⟨2 * i + 1, hmA, 2 * i, hkA, hcop.symm⟩
  · exfalso
    exact hmk rfl
