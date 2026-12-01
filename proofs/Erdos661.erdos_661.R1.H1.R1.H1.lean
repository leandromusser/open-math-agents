import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-!
# Discrete dyadic-log distance budget to real square-root log bound

For `ε > 0`, choosing `k = max 1 ⌈1 / ε⌉₊` gives `1 / k ≤ ε`. For `2 ≤ n`,
`n < 2 ^ (Nat.log 2 n + 1)` implies `Real.log n ≤ (Nat.log 2 n + 1) * Real.log 2 ≤ Nat.log 2 n + 1`,
so `(k * d) ^ 2 * (Nat.log 2 n + 1) ≤ n ^ 2` yields `(d : ℝ) ≤ ε * (n / (Real.log n).sqrt)`.
-/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  let k : ℕ := max 1 ⌈1 / ε⌉₊
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hkε : (1 : ℝ) ≤ (k : ℝ) * ε := by
    have h1 : 1 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 1 ⌈1 / ε⌉₊)
    exact (div_le_iff₀ hε).mp h1
  refine ⟨k, hk_pos, fun n d hn hbd => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_pos : 0 < (Real.log (n : ℝ)).sqrt := Real.sqrt_pos.mpr hlog_pos
  have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hn_pos hpow.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n + 1)]
  have hsq : ((k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hbdR : ((k : ℝ) * (d : ℝ)) ^ 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hbd
    calc ((k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2
        = ((k : ℝ) * (d : ℝ)) ^ 2 * (Real.log (n : ℝ)).sqrt ^ 2 := by ring
      _ = ((k : ℝ) * (d : ℝ)) ^ 2 * Real.log (n : ℝ) := by rw [Real.sq_sqrt hlog_pos.le]
      _ ≤ ((k : ℝ) * (d : ℝ)) ^ 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 := hbdR
  have hlin : (k : ℝ) * (d : ℝ) * (Real.log (n : ℝ)).sqrt ≤ (n : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg hkR_pos.le (Nat.cast_nonneg d)) hsqrt_pos.le]
  have hdiv : (d : ℝ) ≤ (1 / (k : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)).sqrt) := by
    rw [one_div, inv_mul_eq_div, div_div, le_div_iff₀ (mul_pos hsqrt_pos hkR_pos)]
    linarith
  have h1k : 1 / (k : ℝ) ≤ ε := (div_le_iff₀ hkR_pos).mpr (by linarith)
  exact hdiv.trans (mul_le_mul_of_nonneg_right h1k (by positivity))
