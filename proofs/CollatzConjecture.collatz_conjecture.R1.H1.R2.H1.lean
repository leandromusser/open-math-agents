import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2
import Mathlib

/-!
Residue-class bookkeeping for the Collatz map `collatzStep`.

* If `n mod 32 ∉ {7, 15, 27, 31}`, the orbit drops below `n` within at most 8 steps: one step for
  even `n`, three for `n ≡ 1 (mod 4)`, six for `n ≡ 3 (mod 16)` and eight for `n ≡ 11, 23 (mod 32)`.
* Otherwise `n mod 9 ∈ {2, 8}` or `n mod 27 ∈ {13, 22}` (the other residues prime to 3 are excluded
  by hypothesis). For `n ≡ 2 (mod 3)` the number `x = (2 n - 1) / 3 < n` reaches `n` in two steps;
  for `n ≡ 13, 22 (mod 27)` the number `x = (8 n - 5) / 9 < n` reaches `n` in five steps. In each
  case `x` is not a multiple of `3`.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R2_H1

open CollatzConjecture

lemma se (m : ℕ) (h : m % 2 = 0) : collatzStep m = m / 2 := by
  have he : Even m := ⟨m / 2, by omega⟩
  simp [collatzStep, he]

lemma so (m : ℕ) (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : ¬ Even m := by
    rintro ⟨r, hr⟩
    omega
  simp [collatzStep, hne]

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R2_H1

open CollatzConjecture OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2.H1 := by
  intro n hn h3 hbad
  by_cases hA : (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31)
  · right
    have hB : ¬ (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4) := fun hB => hbad ⟨hA, hB⟩
    have hcase : n % 9 = 2 ∨ n % 9 = 8 ∨ n % 27 = 13 ∨ n % 27 = 22 := by omega
    rcases hcase with h | h | h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 9 * j + 2 := ⟨n / 9, by omega⟩
      have p0 : collatzStep (6 * j + 1) = 18 * j + 4 := by rw [so _ (by omega)]; omega
      have p1 : collatzStep (18 * j + 4) = 9 * j + 2 := by rw [se _ (by omega)]; omega
      refine ⟨6 * j + 1, 2, by omega, by omega, by omega, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [p0, p1]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 9 * j + 8 := ⟨n / 9, by omega⟩
      have p0 : collatzStep (6 * j + 5) = 18 * j + 16 := by rw [so _ (by omega)]; omega
      have p1 : collatzStep (18 * j + 16) = 9 * j + 8 := by rw [se _ (by omega)]; omega
      refine ⟨6 * j + 5, 2, by omega, by omega, by omega, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [p0, p1]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 27 * j + 13 := ⟨n / 27, by omega⟩
      have p0 : collatzStep (24 * j + 11) = 72 * j + 34 := by rw [so _ (by omega)]; omega
      have p1 : collatzStep (72 * j + 34) = 36 * j + 17 := by rw [se _ (by omega)]; omega
      have p2 : collatzStep (36 * j + 17) = 108 * j + 52 := by rw [so _ (by omega)]; omega
      have p3 : collatzStep (108 * j + 52) = 54 * j + 26 := by rw [se _ (by omega)]; omega
      have p4 : collatzStep (54 * j + 26) = 27 * j + 13 := by rw [se _ (by omega)]; omega
      refine ⟨24 * j + 11, 5, by omega, by omega, by omega, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [p0, p1, p2, p3, p4]
    · obtain ⟨j, rfl⟩ : ∃ j, n = 27 * j + 22 := ⟨n / 27, by omega⟩
      have p0 : collatzStep (24 * j + 19) = 72 * j + 58 := by rw [so _ (by omega)]; omega
      have p1 : collatzStep (72 * j + 58) = 36 * j + 29 := by rw [se _ (by omega)]; omega
      have p2 : collatzStep (36 * j + 29) = 108 * j + 88 := by rw [so _ (by omega)]; omega
      have p3 : collatzStep (108 * j + 88) = 54 * j + 44 := by rw [se _ (by omega)]; omega
      have p4 : collatzStep (54 * j + 44) = 27 * j + 22 := by rw [se _ (by omega)]; omega
      refine ⟨24 * j + 19, 5, by omega, by omega, by omega, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [p0, p1, p2, p3, p4]
  · left
    have hcase : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 := by omega
    rcases hcase with h | h | h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 0 := ⟨n / 2, by omega⟩
      have d0 : collatzStep (2 * k + 0) = 1 * k + 0 := by rw [se _ (by omega)]; omega
      refine ⟨1, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [d0]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      have d0 : collatzStep (4 * k + 1) = 12 * k + 4 := by rw [so _ (by omega)]; omega
      have d1 : collatzStep (12 * k + 4) = 6 * k + 2 := by rw [se _ (by omega)]; omega
      have d2 : collatzStep (6 * k + 2) = 3 * k + 1 := by rw [se _ (by omega)]; omega
      refine ⟨3, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [d0, d1, d2]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = 16 * k + 3 := ⟨n / 16, by omega⟩
      have d0 : collatzStep (16 * k + 3) = 48 * k + 10 := by rw [so _ (by omega)]; omega
      have d1 : collatzStep (48 * k + 10) = 24 * k + 5 := by rw [se _ (by omega)]; omega
      have d2 : collatzStep (24 * k + 5) = 72 * k + 16 := by rw [so _ (by omega)]; omega
      have d3 : collatzStep (72 * k + 16) = 36 * k + 8 := by rw [se _ (by omega)]; omega
      have d4 : collatzStep (36 * k + 8) = 18 * k + 4 := by rw [se _ (by omega)]; omega
      have d5 : collatzStep (18 * k + 4) = 9 * k + 2 := by rw [se _ (by omega)]; omega
      refine ⟨6, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [d0, d1, d2, d3, d4, d5]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = 32 * k + 11 := ⟨n / 32, by omega⟩
      have d0 : collatzStep (32 * k + 11) = 96 * k + 34 := by rw [so _ (by omega)]; omega
      have d1 : collatzStep (96 * k + 34) = 48 * k + 17 := by rw [se _ (by omega)]; omega
      have d2 : collatzStep (48 * k + 17) = 144 * k + 52 := by rw [so _ (by omega)]; omega
      have d3 : collatzStep (144 * k + 52) = 72 * k + 26 := by rw [se _ (by omega)]; omega
      have d4 : collatzStep (72 * k + 26) = 36 * k + 13 := by rw [se _ (by omega)]; omega
      have d5 : collatzStep (36 * k + 13) = 108 * k + 40 := by rw [so _ (by omega)]; omega
      have d6 : collatzStep (108 * k + 40) = 54 * k + 20 := by rw [se _ (by omega)]; omega
      have d7 : collatzStep (54 * k + 20) = 27 * k + 10 := by rw [se _ (by omega)]; omega
      refine ⟨8, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [d0, d1, d2, d3, d4, d5, d6, d7]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = 32 * k + 23 := ⟨n / 32, by omega⟩
      have d0 : collatzStep (32 * k + 23) = 96 * k + 70 := by rw [so _ (by omega)]; omega
      have d1 : collatzStep (96 * k + 70) = 48 * k + 35 := by rw [se _ (by omega)]; omega
      have d2 : collatzStep (48 * k + 35) = 144 * k + 106 := by rw [so _ (by omega)]; omega
      have d3 : collatzStep (144 * k + 106) = 72 * k + 53 := by rw [se _ (by omega)]; omega
      have d4 : collatzStep (72 * k + 53) = 216 * k + 160 := by rw [so _ (by omega)]; omega
      have d5 : collatzStep (216 * k + 160) = 108 * k + 80 := by rw [se _ (by omega)]; omega
      have d6 : collatzStep (108 * k + 80) = 54 * k + 40 := by rw [se _ (by omega)]; omega
      have d7 : collatzStep (54 * k + 40) = 27 * k + 20 := by rw [se _ (by omega)]; omega
      refine ⟨8, by norm_num, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [d0, d1, d2, d3, d4, d5, d6, d7]
      omega
