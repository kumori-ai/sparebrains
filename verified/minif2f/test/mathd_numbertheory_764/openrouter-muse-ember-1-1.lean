import Mathlib

open scoped Nat
open scoped Real

/--
Given that $p\ge 7$ is a prime number, evaluate $$1^{-1} \cdot 2^{-1} + 2^{-1} \cdot 3^{-1} + 3^{-1} \cdot 4^{-1} + \cdots + (p-2)^{-1} \cdot (p-1)^{-1} \pmod{p}.$$ -/
theorem mathd_numbertheory_764 (p : ℕ) (h₀ : Nat.Prime p) (h₁ : 7 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 2), (k : ZMod p)⁻¹ * ((k : ZMod p) + 1)⁻¹ = 2 := by
  have hp_pos : 0 < p := h₀.pos
  haveI : NeZero p := ⟨by omega⟩
  haveI : Fact p.Prime := ⟨h₀⟩
  have hne : ∀ n : ℕ, 0 < n → n < p → ((n : ZMod p)) ≠ 0 := by
    intro n hn0 hnp
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p n]
    intro hdvd
    have hle := Nat.le_of_dvd hn0 hdvd
    omega
  have key : ∀ m : ℕ, m ≤ p - 2 →
      ∑ k ∈ Finset.Icc 1 m, (k : ZMod p)⁻¹ * ((k : ZMod p) + 1)⁻¹
        = 1 - ((m : ZMod p) + 1)⁻¹ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm' : m ≤ p - 2 := by omega
      have ih' := ih hm'
      rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
      rw [ih']
      have hcast : ((m : ZMod p) + 1) = ((m + 1 : ℕ) : ZMod p) := by
        push_cast
        ring
      rw [hcast]
      have ha : ((m + 1 : ℕ) : ZMod p) ≠ 0 :=
        hne (m + 1) (by omega) (by omega)
      have hb : ((m + 1 : ℕ) : ZMod p) + 1 ≠ 0 := by
        have heq : ((m + 1 : ℕ) : ZMod p) + 1 = ((m + 2 : ℕ) : ZMod p) := by
          push_cast
          ring
        rw [heq]
        exact hne (m + 2) (by omega) (by omega)
      have hident : ((m + 1 : ℕ) : ZMod p)⁻¹ * (((m + 1 : ℕ) : ZMod p) + 1)⁻¹
          = ((m + 1 : ℕ) : ZMod p)⁻¹ - (((m + 1 : ℕ) : ZMod p) + 1)⁻¹ := by
        field_simp [ha, hb]
        ring
      rw [hident]
      ring
  have hcast2 : ((p - 2 : ℕ) : ZMod p) + 1 = -1 := by
    have hx : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have hnat : p - 1 + 1 = p := by omega
      calc ((p - 1 : ℕ) : ZMod p) + 1 = (((p - 1) + 1 : ℕ) : ZMod p) := by
            push_cast
            ring
        _ = (p : ZMod p) := by rw [hnat]
        _ = 0 := ZMod.natCast_self p
    have heq : ((p - 2 : ℕ) : ZMod p) + 1 = ((p - 1 : ℕ) : ZMod p) := by
      have hnat : p - 2 + 1 = p - 1 := by omega
      calc ((p - 2 : ℕ) : ZMod p) + 1 = (((p - 2) + 1 : ℕ) : ZMod p) := by
            push_cast
            ring
        _ = ((p - 1 : ℕ) : ZMod p) := by rw [hnat]
    rw [heq]
    exact eq_neg_of_add_eq_zero_left hx
  rw [key (p - 2) le_rfl, hcast2]
  have hneg1 : (-1 : ZMod p)⁻¹ = -1 :=
    inv_eq_of_mul_eq_one_left (show (-1 : ZMod p) * (-1) = 1 by ring)
  rw [hneg1]
  ring
