import Mathlib

open scoped Nat
open scoped Real

/--
Find the value of $a_2 + a_4 + a_6 + \dots + a_{98}$ if $a_1$, $a_2$, $a_3$, $\dots$ is an arithmetic progression with common difference 1, and $a_1 + a_2 + a_3 + \dots + a_{98} = 137$. -/
theorem aime_1984_p1 (u : ℕ → ℚ) (h₀ : ∀ n, u (n + 1) = u n + 1)
    (h₁ : ∑ k ∈ Finset.range 98, u k.succ = 137) : ∑ k ∈ Finset.range 49, u (2 * k.succ) = 93 := by
  have hu : ∀ n, u n = u 0 + (n : ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        show u (n + 1) = u 0 + ((n + 1 : ℕ) : ℚ)
        rw [h₀ n, ih]
        push_cast
        ring
  have hnat98 : ∑ k ∈ Finset.range 98, (k + 1) = 4851 := by
    have h99 : ∑ k ∈ Finset.range (98 + 1), k = 4851 := by
      norm_num [Finset.sum_range_id]
    have h := Finset.sum_range_succ' (fun i : ℕ => i) 98
    omega
  have hnat49 : ∑ k ∈ Finset.range 49, (k + 1) = 1225 := by
    have h50 : ∑ k ∈ Finset.range (49 + 1), k = 1225 := by
      norm_num [Finset.sum_range_id]
    have h := Finset.sum_range_succ' (fun i : ℕ => i) 49
    omega
  have hnat_even : ∑ k ∈ Finset.range 49, 2 * (k + 1) = 2450 := by
    have hmul : ∑ k ∈ Finset.range 49, 2 * (k + 1)
        = 2 * ∑ k ∈ Finset.range 49, (k + 1) := by
      rw [Finset.mul_sum]
    rw [hmul, hnat49]
  have h98q : ∑ k ∈ Finset.range 98, ((k : ℚ) + 1) = 4851 := by
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat98
    push_cast at hcast
    exact hcast
  have h49q : ∑ k ∈ Finset.range 49, (2 * ((k : ℚ) + 1)) = 2450 := by
    have hcast := congrArg (fun n : ℕ => (n : ℚ)) hnat_even
    push_cast at hcast
    exact hcast
  have step1 : (∑ k ∈ Finset.range 98, u k.succ)
      = ∑ k ∈ Finset.range 98, (u 0 + ((k : ℚ) + 1)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [hu k.succ, Nat.cast_succ]
  have step2 : (∑ k ∈ Finset.range 49, u (2 * k.succ))
      = ∑ k ∈ Finset.range 49, (u 0 + (2 * ((k : ℚ) + 1))) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hu (2 * k.succ)]
    push_cast
    ring
  rw [step1] at h₁
  rw [step2]
  rw [Finset.sum_add_distrib] at h₁ ⊢
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at h₁ ⊢
  rw [h98q] at h₁
  rw [h49q]
  linarith
