import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1
import Mathlib

/-!
# Dyadic-scale run-length bound to real log / log log bound

Given `H * Nat.log 2 k ≤ C * k` for all `k ≥ K` and `n < 2 ^ k`, taking
`k = Nat.log 2 ⌊x⌋₊ + 1` for sufficiently large real `x` gives `k ≤ 4 * Real.log x` and
`Real.log (Real.log x) ≤ 2 * Nat.log 2 k`, whence
`(H : ℝ) ≤ (8 * C) * Real.log x / Real.log (Real.log x)`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  rintro ⟨C, K, hC0, hdyad⟩
  have hCR_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC0
  refine ⟨8 * (C : ℝ), by positivity, ?_⟩
  let X₀ : ℝ := max ((2 : ℝ) ^ (max K 16)) (Real.exp (Real.exp 2))
  filter_upwards [eventually_ge_atTop X₀] with x hx n hnx H hrun
  have hx_pow : (2 : ℝ) ^ (max K 16) ≤ x := le_trans (le_max_left _ _) hx
  have hx_exp : Real.exp (Real.exp 2) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx_pow
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_pow
  have hlogx_ge : (2 : ℝ) ≤ Real.log x := by
    have h1 : Real.exp 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_exp
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  have hllx_pos : 0 < Real.log (Real.log x) := by
    have h1 : (2 : ℝ) ≤ Real.log (Real.log x) :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((Real.le_log_iff_exp_le hx_pos).mpr hx_exp)
    linarith
  have hfl_ge : 2 ^ (max K 16) ≤ ⌊x⌋₊ := by
    refine Nat.le_floor ?_
    exact_mod_cast hx_pow
  have hfl_pos : 0 < ⌊x⌋₊ := lt_of_lt_of_le (pow_pos (by decide) _) hfl_ge
  let k : ℕ := Nat.log 2 ⌊x⌋₊ + 1
  have hk_ge_max : max K 16 ≤ Nat.log 2 ⌊x⌋₊ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hfl_pos.ne').mpr hfl_ge
  have hkK : K ≤ k := by have := le_max_left K 16; omega
  have hk16 : 16 ≤ k := by have := le_max_right K 16; omega
  have hn_lt_2k : n < 2 ^ k := by
    have h1 : n ≤ ⌊x⌋₊ := Nat.le_floor hnx.le
    have h2 : ⌊x⌋₊ < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
    omega
  have hnat := hdyad k hkK n hn_lt_2k H hrun
  have hk_le_logx : (k : ℝ) ≤ 4 * Real.log x := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hfl_pos.ne'
      exact h1.trans (Nat.floor_le hx0)
    have hlog_pow : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hle1 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ 2 * Real.log x := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊x⌋₊)]
    have hle2 : (k : ℝ) ≤ 2 * (Nat.log 2 ⌊x⌋₊ : ℝ) := by
      have : k ≤ 2 * Nat.log 2 ⌊x⌋₊ := by dsimp [k]; omega
      exact_mod_cast this
    linarith
  have hllx_le_logk : Real.log (Real.log x) ≤ 2 * (Nat.log 2 k : ℝ) := by
    have hx_lt_2k : x < (2 : ℝ) ^ k := by
      have h1 : (⌊x⌋₊ + 1 : ℕ) ≤ 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
      have h2 : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
      exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
    have hlogx_le_k : Real.log x ≤ (k : ℝ) := by
      have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log hx_pos hx_lt_2k.le
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
    have hlogk_le : Real.log (k : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hk_lt_pow.le
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 k + 1)]
    have hlog2k_ge1 : 1 ≤ Nat.log 2 k := by
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
    have hllx_le_logk' : Real.log (Real.log x) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by linarith) hlogx_le_k
    have h1 : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 k : ℝ) := by
      have : Nat.log 2 k + 1 ≤ 2 * Nat.log 2 k := by omega
      exact_mod_cast this
    linarith
  have hnatR : (H : ℝ) * (Nat.log 2 k : ℝ) ≤ (C : ℝ) * (k : ℝ) := by exact_mod_cast hnat
  have hmul : (H : ℝ) * Real.log (Real.log x) ≤ (8 * (C : ℝ)) * Real.log x := by
    have h1 : (H : ℝ) * Real.log (Real.log x) ≤ (H : ℝ) * (2 * (Nat.log 2 k : ℝ)) :=
      mul_le_mul_of_nonneg_left hllx_le_logk (Nat.cast_nonneg H)
    have h2 : (C : ℝ) * (k : ℝ) ≤ (C : ℝ) * (4 * Real.log x) :=
      mul_le_mul_of_nonneg_left hk_le_logx hCR_pos.le
    linarith
  exact (le_div_iff₀ hllx_pos).mpr hmul
