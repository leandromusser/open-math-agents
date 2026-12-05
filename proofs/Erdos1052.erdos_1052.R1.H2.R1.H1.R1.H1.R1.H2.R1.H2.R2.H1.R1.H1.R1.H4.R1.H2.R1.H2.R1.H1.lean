import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
Let `X` be the set of `p ∈ S` such that `p + 1` has an odd prime factor `r ≡ 2 (mod 3)`.

* Since `a` is odd, `3 ∣ 2 ^ a + 1`, and `3 ∣ p + 1` for every `p ∈ S` with `p ≡ 2 (mod 3)`.
  Comparing powers of `3` in the balance (no `p ∈ S` equals `3`) gives at most seven such `p`.
* For `p ∈ X` choose such an `r`. It is prime to `2 ^ (a + 1) · 3 ^ 8 · 43`, so it divides
  `∏ p` and therefore lies in `S`, with `r ≡ 2 (mod 3)`.
* Two different `p, p' ∈ X` cannot share `r`: otherwise `r ^ 2` divides `∏ (p + 1)`, hence the
  squarefree product `∏ p`.

So `p ↦ r` injects `X` into the primes of `S` congruent to `2` modulo `3`.
-/

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro a S ha hS heq
  classical
  have key : ∀ m : ℕ, Nat.Coprime m (2^(a+1) * (3^8 * 43)) →
      m ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) → m ∣ ∏ p ∈ S, p := by
    intro m hm hdvd
    rw [heq] at hdvd
    exact hm.dvd_of_dvd_mul_left hdvd
  have hr_cop : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 →
      Nat.Coprime r (2^(a+1) * (3^8 * 43)) := by
    intro r hr h2 h3
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_two).mpr h2)
    · apply Nat.Coprime.mul_right
      · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_three).mpr (by omega))
      · exact (Nat.coprime_primes hr (by norm_num : (43:ℕ).Prime)).mpr (by omega)
  have hmemS : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 3 = 2 → r ∣ ∏ p ∈ S, (p+1) → r ∈ S := by
    intro r hr h2 h3 hd
    have h1 : r ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) := Dvd.dvd.mul_left hd _
    have h4 := key r (hr_cop r hr h2 h3) h1
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h4
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS q hq).1).mp hrq]
  have hS2 : (S.filter (fun p => p % 3 = 2)).card ≤ 7 := by
    set c := (S.filter (fun p => p % 3 = 2)).card with hc
    have h3a : 3 ∣ 2^a + 1 := by
      obtain ⟨k, rfl⟩ := ha
      rw [Nat.dvd_iff_mod_eq_zero, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hprod : 3 ^ c ∣ ∏ p ∈ S, (p+1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p % 3 = 2)]
      apply Dvd.dvd.mul_right
      rw [hc, ← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    have hall : 3 ^ (c + 1) ∣ (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) := by
      rw [pow_succ]
      have := Nat.mul_dvd_mul hprod h3a
      exact this.trans ⟨2^19, by ring⟩
    rw [heq] at hall
    have hcop : Nat.Coprime (3 ^ (c + 1)) (2^(a+1) * 43 * ∏ p ∈ S, p) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_right _ (by norm_num)
        · norm_num
      · apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes Nat.prime_three (hS p hp).1).mpr (hS p hp).2.symm
    have hre : 2^(a+1) * (3^8 * 43) * ∏ p ∈ S, p = 3^8 * (2^(a+1) * 43 * ∏ p ∈ S, p) := by
      ring
    rw [hre] at hall
    have h8 := hcop.dvd_of_dvd_mul_right hall
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 3)).mp h8
    omega
  let f : ℕ → ℕ := fun p =>
    if h : ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2 then h.choose else 0
  have hf : ∀ p ∈ S.filter (fun p => ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2),
      (f p).Prime ∧ f p ∣ p + 1 ∧ f p ≠ 2 ∧ f p % 3 = 2 := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hfp : f p = h.choose := dif_pos h
    obtain ⟨hmem, h2, h3⟩ := h.choose_spec
    rw [hfp]
    exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem, h2, h3⟩
  calc (S.filter (fun p => ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2)).card
      ≤ (S.filter (fun p => p % 3 = 2)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro p hp
          have hp := Finset.mem_coe.mp hp
          obtain ⟨hpr, hdv, h2, h3⟩ := hf p hp
          have hpS := (Finset.mem_filter.mp hp).1
          exact Finset.mem_filter.mpr
            ⟨hmemS _ hpr h2 h3 (hdv.trans (Finset.dvd_prod_of_mem _ hpS)), h3⟩
        · intro p hp p' hp' hpp
          have hp := Finset.mem_coe.mp hp
          have hp' := Finset.mem_coe.mp hp'
          by_contra hne
          obtain ⟨hpr, hdv, h2, h3⟩ := hf p hp
          obtain ⟨-, hdv', -, -⟩ := hf p' hp'
          rw [← hpp] at hdv'
          have hpS := (Finset.mem_filter.mp hp).1
          have hp'S := (Finset.mem_filter.mp hp').1
          have hsub : ({p, p'} : Finset ℕ) ⊆ S := by
            intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hpS
            · exact hp'S
          have hpair : (∏ i ∈ ({p, p'} : Finset ℕ), (i + 1)) ∣ ∏ i ∈ S, (i + 1) :=
            Finset.prod_dvd_prod_of_subset _ _ _ hsub
          rw [Finset.prod_pair hne] at hpair
          have hrr : f p * f p ∣ ∏ q ∈ S, (q+1) := (Nat.mul_dvd_mul hdv hdv').trans hpair
          have hrrS := key (f p * f p)
            (Nat.Coprime.mul_left (hr_cop _ hpr h2 h3) (hr_cop _ hpr h2 h3)) (Dvd.dvd.mul_left hrr _)
          have hrS : f p ∈ S := hmemS _ hpr h2 h3 (hdv.trans (Finset.dvd_prod_of_mem _ hpS))
          have hsplit : ∏ q ∈ S, q = f p * ∏ q ∈ S.erase (f p), q :=
            (Finset.mul_prod_erase S (fun q => q) hrS).symm
          rw [hsplit] at hrrS
          have hd := Nat.dvd_of_mul_dvd_mul_left hpr.pos hrrS
          obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
          have hqS := Finset.mem_of_mem_erase hq
          have := (Nat.prime_dvd_prime_iff_eq hpr (hS q hqS).1).mp hrq
          exact (Finset.ne_of_mem_erase hq) this.symm
    _ ≤ 7 := hS2
