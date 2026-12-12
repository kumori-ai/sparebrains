import Mathlib

open scoped Nat
open scoped Real

/--
Four positive integers $ a,b,c,$ and $ d$ have a product of 8! and satisfy\begin{align*}ab +{} a +{} b &={} 524\\
bc +{} b +{} c &={} 146\\
cd +{} c +{} d &={} 104.\end{align*} What is $ a -{} d$?

$ \textbf{(A)} \ 4 \qquad \textbf{(B)} \ 6 \qquad \textbf{(C)} \ 8 \qquad \textbf{(D)} \ 10 \qquad \textbf{(E)} \ 12$ -/
theorem amc12_2001_p21 (a b c d : ℕ) (h₀ : a * b * c * d = 8!) (h₁ : a * b + a + b = 524)
    (h₂ : b * c + b + c = 146) (h₃ : c * d + c + d = 104) : ↑a - ↑d = (10 : ℤ) := by
  have hne : a * b * c * d ≠ 0 := by
    rw [h₀]
    norm_num
  have ha0 : a ≠ 0 := by
    intro ha
    apply hne
    simp [ha]
  have hb0 : b ≠ 0 := by
    intro hb
    apply hne
    simp [hb]
  have hc0 : c ≠ 0 := by
    intro hc
    apply hne
    simp [hc]
  have hd0 : d ≠ 0 := by
    intro hd
    apply hne
    simp [hd]
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have h1' : (a + 1) * (b + 1) = 525 := by
    calc
      (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
      _ = 525 := by omega
  have h2' : (b + 1) * (c + 1) = 147 := by
    calc
      (b + 1) * (c + 1) = b * c + b + c + 1 := by ring
      _ = 147 := by omega
  have h3' : (c + 1) * (d + 1) = 105 := by
    calc
      (c + 1) * (d + 1) = c * d + c + d + 1 := by ring
      _ = 105 := by omega
  have hdvd1 : b + 1 ∣ 525 := ⟨a + 1, h1'.symm.trans (Nat.mul_comm _ _)⟩
  have hdvd2 : b + 1 ∣ 147 := ⟨c + 1, h2'.symm⟩
  have hdvd21 : b + 1 ∣ 21 := by
    have h := Nat.dvd_gcd hdvd1 hdvd2
    have hgcd : Nat.gcd 525 147 = 21 := by decide
    rw [hgcd] at h
    exact h
  have hb_le : b ≤ 20 := by
    have hle := Nat.le_of_dvd (by norm_num : 0 < 21) hdvd21
    omega
  have hb_ge : 1 ≤ b := hb_pos
  have hB : b + 1 = 3 ∨ b + 1 = 7 ∨ b + 1 = 21 := by
    interval_cases b <;> norm_num at hdvd21 <;> norm_num
  rcases hB with hB | hB | hB
  · have hb : b = 2 := by omega
    subst hb
    have ha : a = 174 := by omega
    have hc : c = 48 := by omega
    subst ha
    subst hc
    omega
  · have hb : b = 6 := by omega
    subst hb
    have ha : a = 74 := by omega
    have hc : c = 20 := by omega
    subst ha
    subst hc
    have hd : d = 4 := by omega
    subst hd
    norm_num at h₀
  · have hb : b = 20 := by omega
    subst hb
    have ha : a = 24 := by omega
    have hc : c = 6 := by omega
    subst ha
    subst hc
    have hd : d = 14 := by omega
    subst hd
    norm_num
