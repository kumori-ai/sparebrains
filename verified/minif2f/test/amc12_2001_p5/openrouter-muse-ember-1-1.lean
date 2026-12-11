import Mathlib

open scoped Nat
open scoped Real

/-- What is the product of all odd positive integers less than 10000?

$ \textbf{(A)} \ \frac {10000!}{(5000!)^2} \qquad \textbf{(B)} \ \frac {10000!}{2^{5000}} \ \qquad \textbf{(C)} \ \frac {9999!}{2^{5000}} \qquad \textbf{(D)} \ \frac {10000!}{2^{5000} \cdot 5000!} \qquad \textbf{(E)} \ \frac {5000!}{2^{5000}}$ -/
theorem amc12_2001_p5 :
    Finset.prod (Finset.filter (fun x => ¬Even x) (Finset.range 10000)) (id : ℕ → ℕ) =
      10000! / (2 ^ 5000 * 5000!) := by
  have key : ∀ n : ℕ,
      (Finset.prod (Finset.filter (fun x => ¬Even x) (Finset.range (2 * n))) id) *
        (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
      rw [h2]
      have hodd1 : ¬Even (2 * n + 1) := by
        intro h
        obtain ⟨k, hk⟩ := h
        omega
      have heven2 : Even (2 * n) := ⟨n, by ring⟩
      have hrange : Finset.range (2 * n + 2) =
          insert (2 * n + 1) (insert (2 * n) (Finset.range (2 * n))) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have hfilter : Finset.filter (fun x => ¬Even x) (Finset.range (2 * n + 2)) =
          insert (2 * n + 1)
            (Finset.filter (fun x => ¬Even x) (Finset.range (2 * n))) := by
        rw [hrange, Finset.filter_insert, Finset.filter_insert]
        simp [hodd1, heven2]
      have hnotmem : 2 * n + 1 ∉
          Finset.filter (fun x => ¬Even x) (Finset.range (2 * n)) := by
        intro hmem
        rw [Finset.mem_filter] at hmem
        have hlt := Finset.mem_range.mp hmem.1
        omega
      rw [hfilter, Finset.prod_insert hnotmem]
      have hid : (id : ℕ → ℕ) (2 * n + 1) = 2 * n + 1 := rfl
      rw [hid]
      set P := Finset.prod (Finset.filter (fun x => ¬Even x) (Finset.range (2 * n))) id with hP
      have hfact : Nat.factorial (2 * n + 2) =
          (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
        rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ,
          show 2 * n + 1 = (2 * n) + 1 by ring, Nat.factorial_succ]
        ring
      have hden : 2 ^ (n + 1) * Nat.factorial (n + 1) =
          (2 * n + 2) * (2 ^ n * Nat.factorial n) := by
        rw [pow_succ, Nat.factorial_succ]
        ring
      rw [hfact, hden]
      calc (2 * n + 1) * P * ((2 * n + 2) * (2 ^ n * Nat.factorial n))
          = (2 * n + 2) * (2 * n + 1) * (P * (2 ^ n * Nat.factorial n)) := by ring
        _ = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by rw [ih]
  have h := key 5000
  rw [show 2 * 5000 = 10000 by norm_num] at h
  have hpos : 0 < 2 ^ 5000 * Nat.factorial 5000 :=
    Nat.mul_pos (pow_pos (show 0 < 2 by norm_num) 5000) (Nat.factorial_pos 5000)
  rw [← h,
    mul_comm (Finset.prod (Finset.filter (fun x => ¬Even x) (Finset.range 10000)) id)
      (2 ^ 5000 * Nat.factorial 5000),
    Nat.mul_div_cancel_left _ hpos]
