import Mathlib

open scoped Nat
open scoped Real

theorem induction_pprime_pdvdapowpma (p a : ℕ) (h₀ : 0 < a) (h₁ : Nat.Prime p) : p ∣ a ^ p - a := by
  haveI : Fact p.Prime := ⟨h₁⟩
  have hp0 : p ≠ 0 := by
    first
      | exact h₁.pos.ne'
      | exact h₁.ne_zero
      | (have hpos := h₁.pos; omega)
  haveI : NeZero p := ⟨hp0⟩
  have hle : a ≤ a ^ p := by
    first
      | exact Nat.le_self_pow hp0 a
      | exact Nat.le_self_pow h₁.pos a
      | exact le_self_pow₀ h₀ hp0
      | exact Nat.le_self_pow a hp0
  have hpow : (a : ZMod p) ^ p = (a : ZMod p) := by
    first
      | exact ZMod.pow_card (a : ZMod p)
      | exact ZMod.pow_card p (a : ZMod p)
      | exact FiniteField.pow_card (a : ZMod p)
      | simp [FiniteField.pow_card, ZMod.card]
  have hcast : ((a ^ p - a : ℕ) : ZMod p) = 0 := by
    first
      | rw [Nat.cast_sub hle, Nat.cast_pow, hpow, sub_self]
      | simp [Nat.cast_sub hle, hpow]
  first
    | exact (CharP.cast_eq_zero_iff (ZMod p) p _).mp hcast
    | exact (CharP.cast_eq_zero_iff _ _ _).mp hcast
    | exact (CharP.natCast_eq_zero_iff (ZMod p) p _).mp hcast
    | exact (CharP.natCast_eq_zero_iff _ _ _).mp hcast
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    | exact (ZMod.natCast_eq_zero_iff_dvd _ _).mp hcast
    | exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
