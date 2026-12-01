import OMAReductions.R_oeis_a248183_R1
import Mathlib

/-!
# Minimality of `proposal n` in the defining set of OEIS A248183

We prove `OMA.R_oeis_a248183_R1.H2`: for every `n > 1` and every `m > 0` with
`tail m < 1 / (n : ℚ) ^ 2`, we have `proposal n ≤ m`.

Telescoping gives `tail m = 1 / (2 * (m + 1) * (m + 2))`, so `tail m < 1 / n ^ 2` forces
`2 * n ^ 2 + 1 < (2 * m + 3) ^ 2`. Modulo `8`, `(2 * m + 3) ^ 2 ≡ 1 (mod 8)` while
`2 * n ^ 2 + 2, 2 * n ^ 2 + 3, 2 * n ^ 2 + 4` are never `1 (mod 8)`, so `2 * n ^ 2 + 4 < (2 * m + 3) ^ 2`.
Taking integer square roots yields `Nat.sqrt (2 * n ^ 2 + 4) < 2 * m + 3`, whence `proposal n ≤ m`.
-/

open OMA.S_oeis_a248183

namespace A248183H2Proof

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

end A248183H2Proof

theorem OMA.solution : OMA.R_oeis_a248183_R1.H2 := by
  intro n hn m hm
  rcases hm with ⟨_, hlt⟩
  rw [A248183H2Proof.tail_eq m] at hlt
  have hden1 : (0 : ℚ) < 2 * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by positivity
  have hden2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2] at hlt
  have hq : (n : ℚ) ^ 2 < 2 * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by linarith
  have hnat : n ^ 2 < 2 * (m + 1) * (m + 2) := by exact_mod_cast hq
  have hsq1 : 2 * n ^ 2 + 1 < (2 * m + 3) ^ 2 := by nlinarith
  have hmod_lhs : (2 * m + 3) ^ 2 % 8 = 1 := by
    have : (2 * m + 3) ^ 2 = 4 * m * (m + 3) + 9 := by ring
    have hev : 2 ∣ m * (m + 3) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t + 3), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 2), by ring⟩
    obtain ⟨q, hq'⟩ := hev
    have h8 : (2 * m + 3) ^ 2 = 8 * (q + 1) + 1 := by nlinarith
    omega
  have hmod_n : 2 * n ^ 2 % 8 = 0 ∨ 2 * n ^ 2 % 8 = 2 := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left
      have : 2 * (t + t) ^ 2 = 8 * t ^ 2 := by ring
      omega
    · right
      have : 2 * (2 * t + 1) ^ 2 = 8 * (t ^ 2 + t) + 2 := by ring
      omega
  have hsq4 : 2 * n ^ 2 + 4 < (2 * m + 3) ^ 2 := by omega
  have hs_lt : Nat.sqrt (2 * n ^ 2 + 4) < 2 * m + 3 := by
    by_contra hge
    have hle : 2 * m + 3 ≤ Nat.sqrt (2 * n ^ 2 + 4) := by omega
    have hsq_le : (2 * m + 3) ^ 2 ≤ (Nat.sqrt (2 * n ^ 2 + 4)) ^ 2 := Nat.pow_le_pow_left hle 2
    have hsqrt_le : (Nat.sqrt (2 * n ^ 2 + 4)) ^ 2 ≤ 2 * n ^ 2 + 4 := by
      rw [pow_two]
      exact Nat.sqrt_le (2 * n ^ 2 + 4)
    omega
  unfold proposal
  omega
