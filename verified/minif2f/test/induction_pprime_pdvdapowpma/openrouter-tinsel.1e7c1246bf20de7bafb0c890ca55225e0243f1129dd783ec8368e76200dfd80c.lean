import Mathlib

open scoped Nat
open scoped Real

theorem induction_pprime_pdvdapowpma (p a : ℕ) (h₀ : 0 < a) (h₁ : Nat.Prime p) : p ∣ a ^ p - a := by
  haveI : Fact p.Prime := ⟨h₁⟩
  have hp : 1 ≤ p := h₁.one_lt.le
  have hle : a ≤ a ^ p := by
    conv_lhs => rw [← pow_one a]
    gcongr <;> omega
  have hmod : a ^ p ≡ a [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ZMod.pow_card _
  exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
