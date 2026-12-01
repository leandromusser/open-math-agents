import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1
import Mathlib

/-!
# Iterated dyadic logarithm bounded by four times the iterated real logarithm

Since `1 / 2 < Real.log 2`, we have `(Nat.log 2 n : ℝ) ≤ 2 * Real.log n` for every `n ≥ 1`.
Applying this three times and absorbing the additive constants once
`Real.log (Real.log (Real.log k)) ≥ 2` yields
`(Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ) ≤ 4 * Real.log (Real.log (Real.log k))` eventually.
-/

open Filter

private lemma natLog2_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have ht1 : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht1
  have ht3 : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log (k : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht2
  filter_upwards [ht3.eventually_ge_atTop (2 : ℝ), ht2.eventually_ge_atTop (2 : ℝ),
    ht1.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (16 : ℕ)] with k hL3 hL2 hL1 hk16
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := natLog2_le_two_log (by omega)
  by_cases hA : Nat.log 2 (Nat.log 2 k) = 0
  · rw [hA, Nat.log_zero_right]
    simp only [Nat.cast_zero]
    linarith
  have hA1 : 1 ≤ Nat.log 2 (Nat.log 2 k) := Nat.pos_of_ne_zero hA
  have hB1 : 1 ≤ Nat.log 2 k := by
    by_contra h0
    have : Nat.log 2 k = 0 := by omega
    rw [this, Nat.log_zero_right] at hA
    exact hA rfl
  have h2 : (Nat.log 2 (Nat.log 2 k) : ℝ) ≤ 4 * Real.log (Real.log (k : ℝ)) := by
    have hs := natLog2_le_two_log hB1
    have hlog_mono : Real.log (Nat.log 2 k : ℝ) ≤ Real.log (2 * Real.log (k : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hB1) h1
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_mono
    linarith
  have h3 : (Nat.log 2 (Nat.log 2 (Nat.log 2 k)) : ℝ) ≤
      4 * Real.log (Real.log (Real.log (k : ℝ))) := by
    have hs := natLog2_le_two_log hA1
    have hlog_mono : Real.log (Nat.log 2 (Nat.log 2 k) : ℝ) ≤
        Real.log (4 * Real.log (Real.log (k : ℝ))) :=
      Real.log_le_log (by exact_mod_cast hA1) h2
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_mono
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith
    linarith
  exact h3
