import Mathlib

open scoped Nat
open scoped Real

/--
Find all integers $\,a,b,c\,$ with $\,1< a< b< c\,$ such that \[ (a-1)(b-1)(c-1)  \] is a divisor of $abc-1.$ -/
theorem imo_1992_p1 :
    { (p, q, r) | (p : ℤ) (q : ℤ) (r : ℤ) (h₀ : 1 < p ∧ p < q ∧ q < r)
      (h₁ : (p - 1) * (q - 1) * (r - 1) ∣ p * q * r - 1) } =
    {(2, 4, 8), (3, 5, 15)} := by
  ext ⟨p, q, r⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨p, q, r, h0, h1, rfl, rfl, rfl⟩
    obtain ⟨hp1, hpq, hqr⟩ := h0
    obtain ⟨k, hk⟩ := h1
    set X : ℤ := p - 1 with hXdef
    set Y : ℤ := q - 1 with hYdef
    set Z : ℤ := r - 1 with hZdef
    have hp : p = X + 1 := by linarith
    have hq : q = Y + 1 := by linarith
    have hr : r = Z + 1 := by linarith
    have hXpos : 0 < X := by linarith
    have hYpos : 0 < Y := by linarith
    have hZpos : 0 < Z := by linarith
    have hXY : X < Y := by linarith
    have hYZ : Y < Z := by linarith
    have hXYpos : 0 < X * Y := mul_pos hXpos hYpos
    have hYZpos : 0 < Y * Z := mul_pos hYpos hZpos
    have hZXpos : 0 < Z * X := mul_pos hZpos hXpos
    have hXYZpos : 0 < X * Y * Z := by positivity
    have hSpos : 0 < X * Y + Y * Z + Z * X + X + Y + Z := by
      linarith [hXYpos, hYZpos, hZXpos, hXpos, hYpos, hZpos]
    have hS : X * Y + Y * Z + Z * X + X + Y + Z = (k - 1) * (X * Y * Z) := by
      have e : p * q * r - 1 = X * Y * Z + (X * Y + Y * Z + Z * X + X + Y + Z) := by
        rw [hp, hq, hr]; ring
      rw [e] at hk
      linear_combination hk
    set t : ℤ := k - 1 with htdef
    have htpos : 0 < t := by
      by_contra h
      push_neg at h
      have hle : t * (X * Y * Z) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hXYZpos)
      linarith [hS, hSpos, hle]
    have hX1 : 1 ≤ X := hXpos
    rcases (by omega : X = 1 ∨ X = 2 ∨ 3 ≤ X) with hXeq | hXeq | hX3
    · -- X = 1, p = 2
      have hp2 : p = 2 := by linarith
      have hY2 : 2 ≤ Y := by linarith
      have hZ3 : 3 ≤ Z := by linarith
      have hS1 : Y * Z + 2 * Y + 2 * Z + 1 = t * (Y * Z) := by
        rw [hXeq] at hS
        linear_combination hS
      have hlt : Y * Z + 2 * Y + 2 * Z + 1 < 3 * (Y * Z) := by
        have hprod : (2 : ℤ) ≤ (Y - 1) * (Z - 1) := by
          calc (2 : ℤ) = 1 * 2 := by norm_num
          _ ≤ (Y - 1) * (Z - 1) :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        nlinarith [hprod]
      have ht2 : t ≤ 2 := by
        by_contra h
        push_neg at h
        have hge : 3 * (Y * Z) ≤ t * (Y * Z) :=
          mul_le_mul_of_nonneg_right (by omega : 3 ≤ t) (le_of_lt hYZpos)
        linarith [hS1, hlt, hge]
      rcases (by omega : t = 1 ∨ t = 2) with ht | ht
      · rw [ht] at hS1
        exfalso
        linarith [hS1, hY2, hZ3]
      · rw [ht] at hS1
        have heq : 2 * Y + 2 * Z + 1 = Y * Z := by linarith [hS1]
        have hYne : Y ≠ 2 := by
          intro h; rw [h] at heq; linarith
        have hY3 : 3 ≤ Y := by omega
        have hprod5 : (Y - 2) * (Z - 2) = 5 := by linear_combination -heq
        have hY7 : Y ≤ 7 := by
          have hnonneg : 0 ≤ (Y - 2) * (Z - 3) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [hprod5, hnonneg]
        interval_cases Y
        · have hZ7 : Z = 7 := by omega
          exact Or.inl ⟨by linarith, by linarith, by linarith⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
    · -- X = 2, p = 3
      have hp3 : p = 3 := by linarith
      have hY3 : 3 ≤ Y := by linarith
      have hZ4 : 4 ≤ Z := by linarith
      have hS1 : Y * Z + 3 * Y + 3 * Z + 2 = t * (2 * (Y * Z)) := by
        rw [hXeq] at hS
        linear_combination hS
      have hlt : Y * Z + 3 * Y + 3 * Z + 2 < 2 * (2 * (Y * Z)) := by
        have hprod : (6 : ℤ) ≤ (Y - 1) * (Z - 1) := by
          calc (6 : ℤ) = 2 * 3 := by norm_num
          _ ≤ (Y - 1) * (Z - 1) :=
            mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        nlinarith [hprod]
      have ht1 : t = 1 := by
        by_contra hne
        have ht2 : 2 ≤ t := by omega
        have hge : 2 * (2 * (Y * Z)) ≤ t * (2 * (Y * Z)) :=
          mul_le_mul_of_nonneg_right ht2 (by positivity)
        linarith [hS1, hlt, hge]
      rw [ht1] at hS1
      have heq : 3 * Y + 3 * Z + 2 = Y * Z := by linarith [hS1]
      have hYne : Y ≠ 3 := by
        intro h; rw [h] at heq; linarith
      have hY4 : 4 ≤ Y := by omega
      have hprod11 : (Y - 3) * (Z - 3) = 11 := by linear_combination -heq
      have hY14 : Y ≤ 14 := by
        have hnonneg : 0 ≤ (Y - 3) * (Z - 4) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith [hprod11, hnonneg]
      interval_cases Y
      · have hZ14 : Z = 14 := by omega
        exact Or.inr ⟨by linarith, by linarith, by linarith⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · -- X ≥ 3 impossible
      have hY4 : 4 ≤ Y := by linarith
      have hZ5 : 5 ≤ Z := by linarith
      have b1 : 5 * (X * Y) ≤ X * Y * Z := by
        calc 5 * (X * Y) = (X * Y) * 5 := by ring
        _ ≤ (X * Y) * Z :=
          mul_le_mul_of_nonneg_left hZ5 (le_of_lt hXYpos)
        _ = X * Y * Z := by ring
      have b2 : 3 * (Y * Z) ≤ X * Y * Z := by
        calc 3 * (Y * Z) = (Y * Z) * 3 := by ring
        _ ≤ (Y * Z) * X :=
          mul_le_mul_of_nonneg_left hX3 (le_of_lt hYZpos)
        _ = X * Y * Z := by ring
      have b3 : 4 * (Z * X) ≤ X * Y * Z := by
        calc 4 * (Z * X) = (Z * X) * 4 := by ring
        _ ≤ (Z * X) * Y :=
          mul_le_mul_of_nonneg_left hY4 (le_of_lt hZXpos)
        _ = X * Y * Z := by ring
      have b4 : 20 * X ≤ X * Y * Z := by
        have hYZ20 : (20 : ℤ) ≤ Y * Z := by
          calc (20 : ℤ) = 4 * 5 := by norm_num
          _ ≤ Y * Z := mul_le_mul hY4 hZ5 (by norm_num) (by linarith)
        calc 20 * X = X * 20 := by ring
        _ ≤ X * (Y * Z) := mul_le_mul_of_nonneg_left hYZ20 (le_of_lt hXpos)
        _ = X * Y * Z := by ring
      have b5 : 15 * Y ≤ X * Y * Z := by
        have hXZ15 : (15 : ℤ) ≤ X * Z := by
          calc (15 : ℤ) = 3 * 5 := by norm_num
          _ ≤ X * Z := mul_le_mul hX3 hZ5 (by norm_num) (by linarith)
        calc 15 * Y = Y * 15 := by ring
        _ ≤ Y * (X * Z) := mul_le_mul_of_nonneg_left hXZ15 (le_of_lt hYpos)
        _ = X * Y * Z := by ring
      have b6 : 12 * Z ≤ X * Y * Z := by
        have hXY12 : (12 : ℤ) ≤ X * Y := by
          calc (12 : ℤ) = 3 * 4 := by norm_num
          _ ≤ X * Y := mul_le_mul hX3 hY4 (by norm_num) (by linarith)
        calc 12 * Z = Z * 12 := by ring
        _ ≤ Z * (X * Y) := mul_le_mul_of_nonneg_left hXY12 (le_of_lt hZpos)
        _ = X * Y * Z := by ring
      have hlt : X * Y + Y * Z + Z * X + X + Y + Z < X * Y * Z := by
        linarith [b1, b2, b3, b4, b5, b6, hXYZpos]
      have hge : X * Y * Z ≤ t * (X * Y * Z) := by
        calc X * Y * Z = 1 * (X * Y * Z) := by ring
        _ ≤ t * (X * Y * Z) :=
          mul_le_mul_of_nonneg_right htpos (le_of_lt hXYZpos)
      exfalso
      linarith [hS, hlt, hge]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨2, 4, 8, by norm_num, by norm_num, rfl, rfl, rfl⟩
    · exact ⟨3, 5, 15, by norm_num, by norm_num, rfl, rfl, rfl⟩
