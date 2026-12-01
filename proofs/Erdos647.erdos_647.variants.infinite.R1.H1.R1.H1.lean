import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1
import Mathlib

/-!
# Splitting the divisor-count product at a prime threshold `B`

For any `m > 0`, `m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1)`.
Splitting `m.primeFactors` into primes `≤ B` and primes `> B` and bounding `e + 1 ≤ 2 ^ e` on
the large primes yields
`m.divisors.card ≤ (∏ p ≤ B, (e_p + 1)) * 2 ^ (∑ p > B, e_p)`.
-/

open Finset
open scoped BigOperators

private lemma add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro hsplit K
  obtain ⟨t, hKt, hpr, hbd⟩ := hsplit K
  refine ⟨t, hKt, hpr, fun j hj0 hjK hjnot => ?_⟩
  obtain ⟨B, hB⟩ := hbd j hj0 hjK hjnot
  let m : ℕ := 2520 * t - j
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hcard : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm0
  have hsplit_prod : ∏ p ∈ m.primeFactors, (m.factorization p + 1) =
      (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
      (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1)) := by
    have hcomp : m.primeFactors.filter (fun p => ¬ p ≤ B) = m.primeFactors.filter (B < ·) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [← hcomp, Finset.prod_filter_mul_prod_filter_not]
  have hlarge : ∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1) ≤
      2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun p _ => add_one_le_two_pow (m.factorization p)
  calc m.divisors.card
      = (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
          (∏ p ∈ m.primeFactors.filter (B < ·), (m.factorization p + 1)) :=
        hcard.trans hsplit_prod
    _ ≤ (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
          2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) :=
        Nat.mul_le_mul_left _ hlarge
    _ ≤ j + 2 := hB
