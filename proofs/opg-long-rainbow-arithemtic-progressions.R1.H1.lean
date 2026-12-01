import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1
import Mathlib

/-!
# Real quadratic constants from integer bounds for rainbow arithmetic progressions

Given positive natural `a` and natural `b` with `k ^ 2 ≤ a * T k` and `T k ≤ b * k ^ 2` for all
`k ≥ 3`, setting `c₁ = 1 / a` and `c₂ = b + 1` gives `0 < c₁, 0 < c₂` and
`c₁ * k ^ 2 ≤ T k ≤ c₂ * k ^ 2` for all `k ≥ 3`.
-/

open OMA.S_opg_long_rainbow_arithemtic_progressions

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, hbd⟩
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), (b : ℝ) + 1, by positivity, by positivity, fun k hk => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd k hk
  constructor
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ haR]
    have hloR : ((k ^ 2 : ℕ) : ℝ) ≤ ((a * T k : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at hloR
    linarith
  · have hhiR : (T k : ℝ) ≤ ((b * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hhiR
    nlinarith [sq_nonneg (k : ℝ)]
