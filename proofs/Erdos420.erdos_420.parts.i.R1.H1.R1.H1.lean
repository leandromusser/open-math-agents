import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1
import Mathlib

/-!
# Cofactor certificate conversion to real-log width bounds

Since `Real.exp 1 < 3`, we have `1 ≤ Real.log 3`, hence `(Nat.log 3 x : ℝ) ≤ Real.log x` for
all `1 ≤ x`. Taking `p = (x + j) / s` converts integer `Nat.log 3`-width cofactor certificates
directly into prime products `s * p ∈ (x, x + ⌊Real.log x ^ A⌋₊]`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop (1 : ℕ)] with x hx hx1
  obtain ⟨j, s, hj0, hjle, hs0, hsle, hsdvd, hss, hp⟩ := hx
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hnatlog : (Nat.log 3 x : ℝ) ≤ Real.log (x : ℝ) := by
    have hpow : (3 : ℝ) ^ Nat.log 3 x ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 (by omega : x ≠ 0)
    have h1 : Real.log ((3 : ℝ) ^ Nat.log 3 x) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 x)]
  have hpow_le : ((Nat.log 3 x) ^ A : ℕ) ≤ ⌊Real.log (x : ℝ) ^ A⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog A
  refine ⟨(x + j) / s, s, hp, hs0, ?_, hsle.trans hpow_le, ?_, ?_⟩
  · have hmul : s * ((x + j) / s) = x + j := Nat.mul_div_cancel' hsdvd
    nlinarith
  · rw [Nat.mul_div_cancel' hsdvd]
    omega
  · rw [Nat.mul_div_cancel' hsdvd]
    omega
