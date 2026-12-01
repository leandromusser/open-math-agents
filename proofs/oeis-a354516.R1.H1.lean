import OMAReductions.R_oeis_a354516_R1
import Mathlib

/-!
# Prime-divisor characterization of solutions to `m - gpf(m) = k`

For `k = 0`, every prime `p` satisfies `2 ≤ p` and `p - gpf p = 0`, so the solution set
is infinite and its `encard` is `⊤`.

For `k ≠ 0`, the map `m ↦ gpf m` with inverse `p ↦ k + p` gives a bijection between
`{m : ℕ | 2 ≤ m ∧ m - gpf m = k}` and `{p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p}`,
establishing the desired equality of extended cardinalities.
-/

open OMA.S_oeis_a354516

private lemma gpf_mem_primeFactors {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have heq : gpf m = m.primeFactors.max' hne := by
    apply le_antisymm
    · exact Finset.sup_le fun q hq => Finset.le_max' _ q hq
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ hne)
  rw [heq]
  exact Finset.max'_mem _ hne

private lemma gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, numSol]
    apply Set.Infinite.encard_eq
    refine Nat.infinite_setOf_prime.mono ?_
    intro p hp
    exact ⟨hp.two_le, by rw [gpf_prime hp, Nat.sub_self]⟩
  · simp only [hk, ↓reduceIte, numSol]
    refine Set.encard_congr
      { toFun := fun ⟨m, hm2, hsub⟩ =>
          have hmem : gpf m ∈ m.primeFactors := gpf_mem_primeFactors hm2
          have hp : (gpf m).Prime := Nat.prime_of_mem_primeFactors hmem
          have hdvd_m : gpf m ∣ m := Nat.dvd_of_mem_primeFactors hmem
          have hle : gpf m ≤ m := Nat.le_of_dvd (by omega) hdvd_m
          have hkp : k + gpf m = m := by omega
          have hdvd_k : gpf m ∣ k := by
            rw [← hsub]
            exact Nat.dvd_sub hdvd_m dvd_rfl
          ⟨gpf m, hp, hdvd_k, by rw [hkp]⟩
        invFun := fun ⟨p, hp, _, hgpf⟩ =>
          ⟨k + p, by have := hp.two_le; omega, by rw [hgpf]; omega⟩
        left_inv := fun ⟨m, hm2, hsub⟩ => by
          have hmem : gpf m ∈ m.primeFactors := gpf_mem_primeFactors hm2
          have hle : gpf m ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem)
          exact Subtype.ext (by dsimp only; omega)
        right_inv := fun ⟨p, _, _, hgpf⟩ => by
          exact Subtype.ext (by dsimp only; exact hgpf) }
