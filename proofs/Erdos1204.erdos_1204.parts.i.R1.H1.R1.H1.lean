import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1
import Mathlib

/-!
# Harmonic upper bound for `Real.log (n + 1)`

Proves `Real.log (n + 1 : ℝ) ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)` by induction on `n`,
applying `Real.log_le_sub_one_of_pos` to `(n + 2) / (n + 1)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp [hpos1.ne']
        ring
      linarith
    have hlog : Real.log (((n + 1 : ℕ) : ℝ) + 1) =
        Real.log ((n : ℝ) + 1) + Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      rw [Real.log_div hpos2.ne' hpos1.ne']
      push_cast
      ring
    linarith
