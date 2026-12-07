import Mathlib

open Function

/-- Mathematics in Lean, Chapter 3 §1 (Implication and the Universal Quantifier), exercise 17. Avigad & Massot, Apache-2.0, commit dd6d752. -/
theorem mil_c03_s01_ex17 {α : Type*} {β : Type*} {γ : Type*} {g : β → γ} {f : α → β} (injg : Injective g) (injf : Injective f) : Injective fun x ↦ g (f x) := by
  intro x1 x2 h
  have h_eq : g (f x1) = g (f x2) := by simpa using h
  have h_f : f x1 = f x2 := by
    apply injg
    exact h_eq
  exact injf h_f
