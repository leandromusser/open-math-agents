import OMAReductions.R_oeis_a354532_R1_H3_R1
import Mathlib

/-!
Below 50, the odd numbers not divisible by 3 or 5 other than 1 are primes, except 49.
For k = 49 the prime 127 divides 2 * (2^49 - 1), and 2 * (2^49 - 1) + 127 equals
3 * 47 * 127 * 62874848207, where 62874848207 has no prime factor up to 127, so the
127-smoothness required by A354525 fails.
-/

namespace OMA.P_oeis_a354532_R1_H3_R1_H1

open OMA.S_oeis_a354532

theorem not49 : ¬ A354532 49 := by
  rintro ⟨-, -, h⟩
  have h127 := h 127 (by norm_num) (by norm_num)
  have hN : Nat.minFac 62874848207 ∣ 2 * (2 ^ 49 - 1) + 127 :=
    (Nat.minFac_dvd _).trans ⟨3 * 47 * 127, by norm_num⟩
  have hle := h127 _ (Nat.minFac_prime (by norm_num)) hN
  have hsmall : ∀ q < 128, 2 ≤ q → ¬ q ∣ 62874848207 := by decide
  exact hsmall _ (by omega) (Nat.minFac_prime (by norm_num)).two_le (Nat.minFac_dvd _)

theorem small : OMA.R_oeis_a354532_R1_H3_R1.H1 := by
  intro k hodd h3 h5 h1 h50 hA
  by_cases h49 : k = 49
  · subst h49
    exact absurd hA not49
  obtain ⟨j, rfl⟩ := hodd
  have hj : j < 25 := by omega
  interval_cases j <;> first | omega | norm_num

end OMA.P_oeis_a354532_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a354532_R1_H3_R1.H1 :=
  OMA.P_oeis_a354532_R1_H3_R1_H1.small
