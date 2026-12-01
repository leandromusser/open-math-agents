import OMAReductions.R_oeis_a248183_R1
import Mathlib

/-!
# Membership of `proposal n` in the defining set of OEIS A248183

We prove `OMA.R_oeis_a248183_R1.H1`: for every `n > 1`, `proposal n = (Nat.sqrt (2 * n ^ 2 + 4) - 1) / 2`
is positive and satisfies `tail (proposal n) < 1 / (n : ℚ) ^ 2`.

Telescoping gives `tail k = 1 / (2 * (k + 1) * (k + 2))`, so `tail k < 1 / n ^ 2` is equivalent to
`2 * n ^ 2 + 1 < (2 * k + 3) ^ 2`. For `k = (Nat.sqrt (2 * n ^ 2 + 4) - 1) / 2` we have
`Nat.sqrt (2 * n ^ 2 + 4) < 2 * k + 3`, hence `2 * n ^ 2 + 4 < (2 * k + 3) ^ 2`.
-/

open OMA.S_oeis_a248183

namespace A248183H1Proof

private lemma tail_eq (k : ℕ) :
    tail k = 1 / (2 * ((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  induction k with
  | zero =>
    unfold tail
    norm_num
  | succ k ih =>
    unfold tail at ih ⊢
    rw [Finset.sum_range_succ]
    have hsub : (1 : ℚ) / 4 -
        ((∑ i ∈ Finset.range k, 1 / (((i : ℚ) + 1) * ((i : ℚ) + 2) * ((i : ℚ) + 3))) +
          1 / (((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3))) =
        (1 / 4 - ∑ i ∈ Finset.range k, 1 / (((i : ℚ) + 1) * ((i : ℚ) + 2) * ((i : ℚ) + 3))) -
          1 / (((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3)) := by ring
    rw [hsub, ih]
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    have h3 : ((k : ℚ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2, h3]
    ring

end A248183H1Proof

theorem OMA.solution : OMA.R_oeis_a248183_R1.H1 := by
  intro n hn
  set s := Nat.sqrt (2 * n ^ 2 + 4)
  set k := proposal n
  have hk_def : k = (s - 1) / 2 := rfl
  have hs_ge3 : 3 ≤ s := by
    rw [Nat.le_sqrt]
    nlinarith
  have hk_pos : 0 < k := by omega
  have hs_lt : s < 2 * k + 3 := by omega
  have hsq : 2 * n ^ 2 + 4 < (2 * k + 3) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (2 * n ^ 2 + 4)
    have hle : s + 1 ≤ 2 * k + 3 := by omega
    have hmul : (s + 1) ^ 2 ≤ (2 * k + 3) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  have hnat : n ^ 2 < 2 * (k + 1) * (k + 2) := by nlinarith
  refine ⟨hk_pos, ?_⟩
  rw [A248183H1Proof.tail_eq k]
  have hden1 : (0 : ℚ) < 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2) := by positivity
  have hden2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hq : (n : ℚ) ^ 2 < 2 * ((k : ℚ) + 1) * ((k : ℚ) + 2) := by exact_mod_cast hnat
  linarith
