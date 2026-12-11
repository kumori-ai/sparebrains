import Mathlib

open scoped Nat
open scoped Real

theorem algebra_absapbon1pabsapbleqsumabsaon1pabsa (a b : ℝ) :
    abs (a + b) / (1 + abs (a + b)) ≤ abs a / (1 + abs a) + abs b / (1 + abs b) := by
  have hx : 0 ≤ |a| := abs_nonneg a
  have hy : 0 ≤ |b| := abs_nonneg b
  have hz : 0 ≤ |a + b| := abs_nonneg _
  have htri : |a + b| ≤ |a| + |b| := by
    have h := norm_add_le a b
    simpa [Real.norm_eq_abs] using h
  have key : ∀ t : ℝ, t ≠ -1 → 1 - 1 / (1 + t) = t / (1 + t) := by
    intro t ht
    have hne : (1 + t) ≠ 0 := by
      intro h
      apply ht
      linarith
    have h1 : (1 : ℝ) - 1 / (1 + t) = ((1 + t) - 1) / (1 + t) := by
      rw [sub_div, div_self hne]
    rw [h1]
    congr 1
    ring
  have ht1 : |a + b| ≠ -1 := by
    intro h
    linarith
  have ht2 : |a| + |b| ≠ -1 := by
    intro h
    linarith
  calc |a + b| / (1 + |a + b|) = 1 - 1 / (1 + |a + b|) := (key _ ht1).symm
    _ ≤ 1 - 1 / (1 + (|a| + |b|)) := by
        have hle : (1 : ℝ) / (1 + (|a| + |b|)) ≤ 1 / (1 + |a + b|) := by
          gcongr <;> linarith
        linarith
    _ = (|a| + |b|) / (1 + (|a| + |b|)) := key _ ht2
    _ ≤ |a| / (1 + |a|) + |b| / (1 + |b|) := by
        rw [add_div]
        gcongr <;> linarith
