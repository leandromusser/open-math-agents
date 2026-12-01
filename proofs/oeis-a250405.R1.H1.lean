import OMAReductions.R_oeis_a250405_R1
import Mathlib

/-!
# Verification that `4294967295` belongs to OEIS A250405

We prove `OMA.R_oeis_a250405_R1.H1`: `T 4294967295`, i.e., `0 < 4294967295` and the multiset of
Euler totients of the divisors of `4294967295 = 2 ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537` equals
the multiset of proper divisors of `4294967296 = 2 ^ 32`.

Because `4294967295` is the product of the five distinct Fermat primes `3, 5, 17, 257, 65537`,
its `32` divisors are the products over subsets `S ⊆ Fin 5` of `2 ^ (2 ^ i) + 1`, whose totients
are `2 ^ (∑ i ∈ S, 2 ^ i)` — covering `{2 ^ j | j < 32} = Nat.properDivisors (2 ^ 32)` bijectively.
-/

open OMA.S_oeis_a250405

namespace A250405H1Proof

private def fermat (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 17
  | 3 => 257
  | _ => 65537

private def prodOf (m : ℕ) : ℕ :=
  ∏ i : Fin 5, if m.testBit i.val then fermat i else 1

private lemma prodOf_totient (m : ℕ) (hm : m < 32) :
    Nat.totient (prodOf m) = 2 ^ m := by
  have h1 : ∀ a b c d e : ℕ,
      (a = 1 ∨ a = 3) → (b = 1 ∨ b = 5) → (c = 1 ∨ c = 17) → (d = 1 ∨ d = 257) → (e = 1 ∨ e = 65537) →
      Nat.totient (a * b * c * d * e) =
        Nat.totient a * Nat.totient b * Nat.totient c * Nat.totient d * Nat.totient e := by
    intro a b c d e ha hb hc hd he
    have hab : Nat.Coprime a b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    have habc : Nat.Coprime (a * b) c := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
    have habcd : Nat.Coprime (a * b * c) d := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        rcases hd with rfl | rfl <;> norm_num
    have habcde : Nat.Coprime (a * b * c * d) e := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    rw [Nat.totient_mul habcde, Nat.totient_mul habcd, Nat.totient_mul habc, Nat.totient_mul hab]
  have hprod : prodOf m =
      (if m.testBit 0 then 3 else 1) * (if m.testBit 1 then 5 else 1) *
      (if m.testBit 2 then 17 else 1) * (if m.testBit 3 then 257 else 1) *
      (if m.testBit 4 then 65537 else 1) := by
    unfold prodOf
    rw [Fin.prod_univ_five]
    simp [fermat]
  rw [hprod, h1 _ _ _ _ _ (by split_ifs <;> simp) (by split_ifs <;> simp)
    (by split_ifs <;> simp) (by split_ifs <;> simp) (by split_ifs <;> simp)]
  have hbit : ∀ (b : Bool) (p k : ℕ), Nat.totient p = 2 ^ k →
      Nat.totient (if b then p else 1) = 2 ^ (if b then k else 0) := by
    intro b p k hp
    cases b <;> simp [hp]
  have ht3 : Nat.totient 3 = 2 ^ 1 := by rw [Nat.totient_prime (by norm_num)]; norm_num
  have ht5 : Nat.totient 5 = 2 ^ 2 := by rw [Nat.totient_prime (by norm_num)]; norm_num
  have ht17 : Nat.totient 17 = 2 ^ 4 := by rw [Nat.totient_prime (by norm_num)]; norm_num
  have ht257 : Nat.totient 257 = 2 ^ 8 := by rw [Nat.totient_prime (by norm_num)]; norm_num
  have ht65537 : Nat.totient 65537 = 2 ^ 16 := by rw [Nat.totient_prime (by norm_num)]; norm_num
  rw [hbit _ _ _ ht3, hbit _ _ _ ht5, hbit _ _ _ ht17, hbit _ _ _ ht257, hbit _ _ _ ht65537]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  refine congrArg (2 ^ ·) ?_
  have hsum : ∀ n : Fin 32,
      (if n.val.testBit 0 then 1 else 0) + (if n.val.testBit 1 then 2 else 0) +
      (if n.val.testBit 2 then 4 else 0) + (if n.val.testBit 3 then 8 else 0) +
      (if n.val.testBit 4 then 16 else 0) = n.val := by
    decide
  exact hsum ⟨m, hm⟩

private lemma divisors_eq :
    Nat.divisors 4294967295 = (Finset.range 32).image prodOf := by
  have hfac : (4294967295 : ℕ) = 3 * 5 * 17 * 257 * 65537 := by norm_num
  have hd3 : Nat.divisors 3 = {1, 3} := Nat.Prime.divisors (by norm_num)
  have hd5 : Nat.divisors 5 = {1, 5} := Nat.Prime.divisors (by norm_num)
  have hd17 : Nat.divisors 17 = {1, 17} := Nat.Prime.divisors (by norm_num)
  have hd257 : Nat.divisors 257 = {1, 257} := Nat.Prime.divisors (by norm_num)
  have hd65537 : Nat.divisors 65537 = {1, 65537} := Nat.Prime.divisors (by norm_num)
  have hcard : (Nat.divisors 4294967295).card = 32 := by
    rw [hfac, Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      hd3, hd5, hd17, hd257, hd65537]
    decide
  have hsub : (Finset.range 32).image prodOf ⊆ Nat.divisors 4294967295 := by
    intro d hd
    simp only [Finset.mem_image, Finset.mem_range] at hd
    rcases hd with ⟨m, hm, rfl⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num⟩
    have hprod : prodOf m =
        (if m.testBit 0 then 3 else 1) * (if m.testBit 1 then 5 else 1) *
        (if m.testBit 2 then 17 else 1) * (if m.testBit 3 then 257 else 1) *
        (if m.testBit 4 then 65537 else 1) := by
      unfold prodOf
      rw [Fin.prod_univ_five]
      simp [fermat]
    rw [hprod, hfac]
    refine mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) ?_) ?_ <;>
      (split_ifs <;> simp)
  have hinj : Set.InjOn prodOf (Finset.range 32) := by
    intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hm1 hm2
    have ht := congrArg Nat.totient heq
    rw [prodOf_totient m1 hm1, prodOf_totient m2 hm2] at ht
    exact Nat.pow_right_injective (by omega : 1 < 2) ht
  have hcard_img : ((Finset.range 32).image prodOf).card = 32 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma properDivisors_eq :
    Nat.properDivisors 4294967296 = (Finset.range 32).image (fun m => 2 ^ m) := by
  have hpow : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  rw [hpow]
  ext d
  simp only [Nat.mem_properDivisors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hdvd, hlt⟩
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).1 hdvd
    refine ⟨k, ?_, rfl⟩
    by_contra hge
    have : k = 32 := by omega
    subst this
    exact lt_irrefl _ hlt
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Nat.pow_dvd_pow 2 (by omega), Nat.pow_lt_pow_right (by omega) hm⟩

end A250405H1Proof

theorem OMA.solution : OMA.R_oeis_a250405_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rw [A250405H1Proof.divisors_eq, show (4294967295 : ℕ) + 1 = 4294967296 by norm_num,
    A250405H1Proof.properDivisors_eq]
  have hinj1 : Set.InjOn A250405H1Proof.prodOf (Finset.range 32) := by
    intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hm1 hm2
    have ht := congrArg Nat.totient heq
    rw [A250405H1Proof.prodOf_totient m1 hm1, A250405H1Proof.prodOf_totient m2 hm2] at ht
    exact Nat.pow_right_injective (by omega : 1 < 2) ht
  have hinj2 : Set.InjOn (fun m : ℕ => 2 ^ m) (Finset.range 32) := by
    intro m1 _ m2 _ heq
    exact Nat.pow_right_injective (by omega : 1 < 2) heq
  rw [Finset.image_val_of_injOn hinj1, Finset.image_val_of_injOn hinj2, Multiset.map_map]
  refine Multiset.map_congr rfl fun m hm => ?_
  have hm' : m < 32 := Finset.mem_range.1 hm
  exact A250405H1Proof.prodOf_totient m hm'
