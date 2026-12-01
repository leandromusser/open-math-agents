import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1
import Mathlib

/-!
# Converting squared integer Sidon bounds to arbitrary real loss parameters

Given `δ > 0`, choosing `m = max 1 ⌈1 / δ⌉₊` gives `1 - δ ≤ (m - 1) / m`. Taking square roots
of `(m - 1) ^ 2 * M ≤ (m * S.card) ^ 2` yields `(1 - δ) * Real.sqrt M ≤ S.card`.
-/

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  let m : ℕ := max 1 ⌈1 / δ⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmδ : (1 : ℝ) ≤ (m : ℝ) * δ := by
    have h1 : 1 / δ ≤ (m : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast le_max_right 1 ⌈1 / δ⌉₊)
    exact (div_le_iff₀ hδ).mp h1
  obtain ⟨M, hML, S, hPS, hsq⟩ := hP m hm1 L
  refine ⟨M, hML, S, hPS, ?_⟩
  have hsqR : (((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ)) ^ 2 ≤ ((m : ℝ) * (S.card : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    have h : (((m - 1) ^ 2 * M : ℕ) : ℝ) ≤ (((m * S.card) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at h
    linarith
  have hlin : ((m - 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) ≤ (m : ℝ) * (S.card : ℝ) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m - 1)) (Real.sqrt_nonneg (M : ℝ)),
      mul_nonneg hmR_pos.le (Nat.cast_nonneg (α := ℝ) S.card)]
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hsub] at hlin
  have hstep : (m : ℝ) * ((1 - δ) * Real.sqrt (M : ℝ)) ≤ (m : ℝ) * (S.card : ℝ) := by
    have h1 : (m : ℝ) * (1 - δ) ≤ (m : ℝ) - 1 := by linarith
    have h2 : (m : ℝ) * (1 - δ) * Real.sqrt (M : ℝ) ≤ ((m : ℝ) - 1) * Real.sqrt (M : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (M : ℝ))
    linarith
  exact le_of_mul_le_mul_left hstep hmR_pos
