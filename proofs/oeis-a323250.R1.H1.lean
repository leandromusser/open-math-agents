import OMAReductions.R_oeis_a323250_R1
import Mathlib

/-!
Proof of `oeis-a323250.R1.H1`: for every exact prime power `p^e` (`e ≥ 2`) dividing a solution
`k = p^e * r` (`r ≥ 2`, `¬ p ∣ r`) to `k^3 ≡ τ(k) [MOD σ(k)]`, we show `p^2 < r^3`,
`∀ t, r ≤ 2^t → e < 3 * t + 7`, and `p^(e - 2) * r^3 ≡ τ(p^e * r) [MOD σ(p^e)]`.
-/

namespace OMA.P_oeis_a323250_R1_H1

open OMA.R_oeis_a323250_R1

private lemma card_divisors_le_self {n : ℕ} (hn : 0 < n) : n.divisors.card ≤ n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := by
    intro d hd
    have hmem := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hmem.1 hn, Nat.le_of_dvd hn hmem.1⟩
  calc n.divisors.card
      ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by simp [Nat.card_Icc]

private lemma card_divisors_mul_prime_pow {p e r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) :
    (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
  have hcop : Nat.Coprime (p ^ e) r := (hp.coprime_iff_not_dvd.mpr hr).pow_left e
  rw [hcop.card_divisors_mul, tau_pow hp]

private lemma two_mul_lt_two_pow {m : ℕ} (hm : 4 ≤ m) : 2 * m < 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
    omega

private lemma linear_lt_four_mul_three_pow (e : ℕ) (he : 3 ≤ e) :
    e + 1 < 4 * 3 ^ (e - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 - 2 = (k + 3 - 2) + 1 by omega, pow_succ]
    omega

private lemma p_sq_lt_r_cube {p e r : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hr : 2 ≤ r)
    (hcop : ¬ p ∣ r)
    (h : (p ^ e * r) ^ 3 ≡ (p ^ e * r).divisors.card [MOD ∑ d ∈ (p ^ e * r).divisors, d]) :
    p ^ 2 < r ^ 3 := by
  by_contra! hle
  have hred := local_reduced hp he hcop h
  have hcap := pow_lt_sigma hp (by omega : 0 < e)
  have hlhs_lt : p ^ (e - 2) * r ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
    calc p ^ (e - 2) * r ^ 3
        ≤ p ^ (e - 2) * p ^ 2 := Nat.mul_le_mul_left _ hle
      _ = p ^ e := by rw [← pow_add, Nat.sub_add_cancel he]
      _ < ∑ d ∈ (p ^ e).divisors, d := hcap
  have htau_r : r.divisors.card ≤ r := card_divisors_le_self (by omega)
  have hp3 : 3 ≤ p := by
    by_contra! hp2
    have hpeq : p = 2 := by have := hp.two_le; omega
    subst hpeq
    have : 2 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
    omega
  have hrhs_lt_lhs : (p ^ e * r).divisors.card < p ^ (e - 2) * r ^ 3 := by
    rw [card_divisors_mul_prime_pow hp hcop]
    by_cases he2 : e = 2
    · subst he2
      simp only [Nat.sub_self, pow_zero, one_mul]
      have h3r : 3 * r.divisors.card ≤ 3 * r := Nat.mul_le_mul_left 3 htau_r
      have hr3 : 3 * r < r ^ 3 := by
        have hsq : 4 ≤ r * r := Nat.mul_le_mul hr hr
        have h4r : 4 * r ≤ r * r * r := Nat.mul_le_mul_right r hsq
        have hcube : r * r * r = r ^ 3 := by ring
        omega
      omega
    · have he3 : 3 ≤ e := by omega
      have hlin := linear_lt_four_mul_three_pow e he3
      have h3pow : 3 ^ (e - 2) ≤ p ^ (e - 2) := Nat.pow_le_pow_left hp3 (e - 2)
      have h4r : 4 * r ≤ r ^ 3 := by
        have hsq : 4 ≤ r * r := Nat.mul_le_mul hr hr
        have h4 : 4 * r ≤ r * r * r := Nat.mul_le_mul_right r hsq
        have hcube : r * r * r = r ^ 3 := by ring
        omega
      calc (e + 1) * r.divisors.card
          ≤ (e + 1) * r := Nat.mul_le_mul_left _ htau_r
        _ < (4 * 3 ^ (e - 2)) * r := Nat.mul_lt_mul_of_pos_right hlin (by omega)
        _ = 3 ^ (e - 2) * (4 * r) := by ring
        _ ≤ p ^ (e - 2) * r ^ 3 := Nat.mul_le_mul h3pow h4r
  have hrhs_lt : (p ^ e * r).divisors.card < ∑ d ∈ (p ^ e).divisors, d :=
    lt_trans hrhs_lt_lhs hlhs_lt
  have heq := hred.eq_of_lt_of_lt hlhs_lt hrhs_lt
  omega

private lemma exp_lt_bound {p e r t : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hr : 2 ≤ r)
    (hcop : ¬ p ∣ r)
    (h : (p ^ e * r) ^ 3 ≡ (p ^ e * r).divisors.card [MOD ∑ d ∈ (p ^ e * r).divisors, d])
    (hrt : r ≤ 2 ^ t) : e < 3 * t + 7 := by
  by_contra! hge
  have hcof := local_cofactor hp hcop h
  have hcap := pow_lt_sigma hp (by omega : 0 < e)
  have h2le : 2 ≤ p := hp.two_le
  have hlhs_lt : r ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
    calc r ^ 3
        ≤ (2 ^ t) ^ 3 := Nat.pow_le_pow_left hrt 3
      _ = 2 ^ (3 * t) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p ^ e := Nat.pow_le_pow_left h2le e
      _ < ∑ d ∈ (p ^ e).divisors, d := hcap
  have htau_r : r.divisors.card ≤ r := card_divisors_le_self (by omega)
  have hm4 : 4 ≤ e - t - 3 := by omega
  have hlin : e + 1 < 2 ^ (e - t - 3) := by
    have h1 : e + 1 ≤ 2 * (e - t - 3) := by omega
    exact lt_of_le_of_lt h1 (two_mul_lt_two_pow hm4)
  have hrhs_lt : (p ^ e * r).divisors.card * p ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
    rw [card_divisors_mul_prime_pow hp hcop]
    calc (e + 1) * r.divisors.card * p ^ 3
        ≤ (e + 1) * r * p ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htau_r)
      _ ≤ (e + 1) * 2 ^ t * p ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrt)
      _ < 2 ^ (e - t - 3) * 2 ^ t * p ^ 3 :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right hlin (pow_pos (by decide) t))
            (pow_pos hp.pos 3)
      _ ≤ p ^ (e - t - 3) * p ^ t * p ^ 3 :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.pow_le_pow_left h2le _) (Nat.pow_le_pow_left h2le _))
      _ = p ^ e := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
      _ < ∑ d ∈ (p ^ e).divisors, d := hcap
  have heq := hcof.eq_of_lt_of_lt hlhs_lt hrhs_lt
  have hpdvd : p ∣ r ^ 3 := by
    rw [heq]
    have hp3dvd : p ∣ p ^ 3 := dvd_pow_self p (by decide)
    exact dvd_mul_of_dvd_right hp3dvd _
  exact hcop (hp.dvd_of_dvd_pow hpdvd)

end OMA.P_oeis_a323250_R1_H1

theorem OMA.solution : OMA.R_oeis_a323250_R1.H1 := by
  intro p e r hp he hr hcop h
  exact ⟨OMA.P_oeis_a323250_R1_H1.p_sq_lt_r_cube hp he hr hcop h,
    fun t hrt => OMA.P_oeis_a323250_R1_H1.exp_lt_bound hp he hr hcop h hrt,
    OMA.R_oeis_a323250_R1.local_reduced hp he hcop h⟩
