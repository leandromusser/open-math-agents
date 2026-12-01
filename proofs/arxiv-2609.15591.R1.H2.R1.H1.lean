import OMAReductions.R_arxiv_2609_15591_R1_H2_R1
import Mathlib

/-!
# Spectral bound for the signed adjacency operator from its square

If `μ` is an eigenvalue of a linear endomorphism `T` over `ℝ`, then `μ ^ 2` is an eigenvalue of
`T ^ 2`. Hence `μ ^ 2 ≤ 4 * (d - 1)` for `3 ≤ d`, giving `|μ| ≤ 2 * Real.sqrt (d - 1)`.
-/

open OMA.S_arxiv_2609_15591

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro hsq d hd V _ _ G _ hRam hnbip
  obtain ⟨σ, hsign, hbound⟩ := hsq d hd V G hRam hnbip
  refine ⟨σ, hsign, fun μ hμ => ?_⟩
  let T := Matrix.toLin' (signedAdj G σ)
  have hμ2 : Module.End.HasEigenvalue (T ^ 2) (μ ^ 2) := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv.2⟩
    rw [Module.End.mem_eigenspace_iff]
    have hTv : T v = μ • v := hv.apply_eq_smul
    change (T * T) v = (μ ^ 2) • v
    rw [Module.End.mul_apply, hTv, map_smul, hTv, smul_smul, sq]
  have hle : μ ^ 2 ≤ 4 * ((d : ℝ) - 1) := hbound (μ ^ 2) hμ2
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsq_eq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 = 4 * ((d : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt hd1]
    ring
  have habs_sq : |μ| ^ 2 ≤ (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
    rw [sq_abs, hsq_eq]
    exact hle
  nlinarith [abs_nonneg μ, Real.sqrt_nonneg ((d : ℝ) - 1)]
