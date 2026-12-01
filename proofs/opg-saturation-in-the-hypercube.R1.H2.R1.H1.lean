import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

/-!
# Convergence of normalized counts under a bounded doubling defect

Given `s (n + 1) ≤ 2 * s n + C`, the shifted normalized sequence `t n = (s n + C : ℝ) / 2 ^ n`
is antitone and nonnegative, hence converges to its infimum `L`. Since `C / 2 ^ n → 0`, the
sequence `(s n : ℝ) / 2 ^ n = t n - C / 2 ^ n` converges to the same limit `L`.
-/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C hstep
  let t : ℕ → ℝ := fun n => ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n
  have ht_anti : Antitone t := by
    refine antitone_nat_of_succ_le fun n => ?_
    dsimp only [t]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [div_le_div_iff₀ hpow1 hpow, pow_succ]
    have hR : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + (C : ℝ) := by exact_mod_cast hstep n
    nlinarith
  have ht_bdd : BddBelow (Set.range t) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [t]
    positivity
  have ht_lim : Tendsto t atTop (𝓝 (⨅ n, t n)) := tendsto_atTop_ciInf ht_anti ht_bdd
  have hC_lim : Tendsto (fun n : ℕ => (C : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ => (C : ℝ) * ((1 / 2 : ℝ)) ^ n) atTop (𝓝 ((C : ℝ) * 0)) :=
      hhalf.const_mul (C : ℝ)
    simp only [mul_zero, one_div, inv_pow, ← div_eq_mul_inv] at hmul
    exact hmul
  refine ⟨⨅ n, t n, ?_⟩
  have hsub := ht_lim.sub hC_lim
  rw [sub_zero] at hsub
  refine hsub.congr fun n => ?_
  dsimp only [t]
  ring
