import OMAReductions.R_oeis_a268000_R1
import Mathlib

/-!
# A268000, step R1.H1: Giuga's lemma

Let `S` be the sum of `k / p` over the primes `p ∣ k` with `(p - 1) ∣ (k - 1)`, and suppose
`k ∣ S - 1`. Fix a prime `q ∣ k`. Every term `k / p` with `p ≠ q` is a multiple of `q`, so
modulo `q` only the term `k / q` can survive. If `q` were not in the sum, `q` would divide `1`.
Hence `q` is in the sum, so `(q - 1) ∣ (k - 1)`, and `q ∣ k / q - 1`.
The last fact shows `q ∤ k / q`, so `q ^ 2 ∤ k` and `k` is squarefree.
-/

theorem OMA.solution : OMA.R_oeis_a268000_R1.H1 := by
  intro k hk hdiv
  set F := k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) with hF
  have hk0 : k ≠ 0 := by omega
  have key : ∀ q ∈ k.primeFactors, q ∈ F ∧ (q : ℤ) ∣ ((k / q : ℕ) : ℤ) - 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    have hqS : (q : ℤ) ∣ (∑ p ∈ F, ((k / p : ℕ) : ℤ)) - 1 :=
      (Int.natCast_dvd_natCast.mpr hqk).trans hdiv
    have hrest : ∀ p ∈ F, p ≠ q → (q : ℤ) ∣ ((k / p : ℕ) : ℤ) := by
      intro p hp hpq
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      apply Int.natCast_dvd_natCast.mpr
      have hk' : k = p * (k / p) := (Nat.mul_div_cancel' hpk).symm
      have hmul : q ∣ p * (k / p) := hk' ▸ hqk
      rcases (Nat.Prime.dvd_mul hqp).mp hmul with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp h).symm hpq
      · exact h
    by_cases hqF : q ∈ F
    · refine ⟨hqF, ?_⟩
      rw [← Finset.add_sum_erase F _ hqF] at hqS
      have h2 : (q : ℤ) ∣ ∑ p ∈ F.erase q, ((k / p : ℕ) : ℤ) :=
        Finset.dvd_sum fun p hp =>
          hrest p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      have e : ((k / q : ℕ) : ℤ) - 1 =
          (((k / q : ℕ) : ℤ) + ∑ p ∈ F.erase q, ((k / p : ℕ) : ℤ) - 1) -
            ∑ p ∈ F.erase q, ((k / p : ℕ) : ℤ) := by ring
      rw [e]
      exact dvd_sub hqS h2
    · exfalso
      have h2 : (q : ℤ) ∣ ∑ p ∈ F, ((k / p : ℕ) : ℤ) :=
        Finset.dvd_sum fun p hp => hrest p hp (fun h => hqF (h ▸ hp))
      have h3 : (q : ℤ) ∣ ((1 : ℕ) : ℤ) := by
        have h4 := dvd_sub h2 hqS
        simpa using h4
      have h5 := Int.natCast_dvd_natCast.mp h3
      exact hqp.one_lt.ne' (Nat.dvd_one.mp h5)
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxk : x ∣ k := (dvd_mul_right x x).trans hxx
    have hxq : x ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hx, hxk, hk0⟩
    have h1 := (key x hxq).2
    have h2 : x ∣ k / x := by
      obtain ⟨c, hc⟩ := hxx
      rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hx.pos]
      exact dvd_mul_right x c
    have h3 : (x : ℤ) ∣ ((1 : ℕ) : ℤ) := by
      have h4 := dvd_sub (Int.natCast_dvd_natCast.mpr h2) h1
      simpa using h4
    have h5 := Int.natCast_dvd_natCast.mp h3
    exact hx.one_lt.ne' (Nat.dvd_one.mp h5)
  · intro p hp
    obtain ⟨hpF, hpd⟩ := key p hp
    refine ⟨(Finset.mem_filter.mp hpF).2, ?_⟩
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    have hpos : 1 ≤ k / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hpk) (Nat.prime_of_mem_primeFactors hp).pos
    have e : ((k / p - 1 : ℕ) : ℤ) = ((k / p : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub hpos]
      simp
    rw [← e] at hpd
    exact Int.natCast_dvd_natCast.mp hpd
