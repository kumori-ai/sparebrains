import Mathlib

open scoped Nat
open scoped Real

theorem induction_pprime_pdvdapowpma (p a : ℕ) (h₀ : 0 < a) (h₁ : Nat.Prime p) : p ∣ a ^ p - a := by
  haveI : Fact p.Prime := ⟨h₁⟩
  have hle : a ≤ a ^ p := by
    calc a = a ^ 1 := (pow_one a).symm
    _ ≤ a ^ p := Nat.pow_le_pow_right h₀ h₁.pos
  have hmod : a ≡ a ^ p [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact (ZMod.pow_card (a : ZMod p)).symm
  exact (Nat.modEq_iff_dvd' hle).mp hmod
