import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1
import Mathlib

/-!
If `p ≠ r`, then `2`, `p` and `r` are pairwise coprime divisors of the even number `n`,
so `2 * (p * r) ∣ n` and `2 * (p * r) ≤ n`. Combined with `n < 2 * (p * p)` this gives
`r < p`, and combined with `n < 2 * (r * r)` it gives `p < r`, a contradiction.
-/

theorem OMA.solution : OMA.R_Erdos430_erdos_430_R1_H1_R1.H2 := by
  intro n p r hn he hp hr hp3 hr3 hnp hnr hpn hrn
  by_contra hne
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hne
  have hpr : p * r ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpn hrn
  have h2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hc2 : Nat.Coprime 2 (p * r) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    · exact (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have h2pr : 2 * (p * r) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc2 h2 hpr
  have hle : 2 * (p * r) ≤ n := Nat.le_of_dvd hn h2pr
  have h1 : r < p := by
    by_contra h
    push_neg at h
    have : p * p ≤ p * r := Nat.mul_le_mul_left p h
    omega
  have h3 : p < r := by
    by_contra h
    push_neg at h
    have : r * r ≤ p * r := Nat.mul_le_mul_right r h
    omega
  omega
