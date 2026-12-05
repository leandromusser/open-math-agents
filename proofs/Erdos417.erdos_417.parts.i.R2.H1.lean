import OMAReductions.R_Erdos417_erdos_417_parts_i_R2
import Mathlib

/-!
# Erdős 417 (i), step R2.H1: many distinct totients

Let `D x` be the set of values `φ m` for `1 ≤ m ≤ x`. We show that
`(log₂ ⌊x⌋ + 1) / |D x| → 0`.

For `a, b < k` the numbers `m = 2 ^ (a + 1) * 3 ^ (b + 1)` are at most `6 ^ k`, and
`φ m = 2 ^ (a + 1) * 3 ^ b`. These values are pairwise distinct (compare the
exponents of `2` and `3`), so `|D x| ≥ k ^ 2` as soon as `6 ^ k ≤ x`. With
`k = log₆ ⌊x⌋` we have `log₂ ⌊x⌋ + 1 ≤ 3 k + 3`, so the ratio is at most
`(3 k + 3) / k ^ 2 ≤ 6 / k`, which tends to `0`.
-/

namespace OMA.Erdos417PartsIH1

open Filter Topology

lemma totient_formula (a b : ℕ) :
    Nat.totient (2 ^ (a + 1) * 3 ^ (b + 1)) = 2 ^ (a + 1) * 3 ^ b := by
  have hc : Nat.Coprime (2 ^ (a + 1)) (3 ^ (b + 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_three]
  ring

lemma exps_inj {a b c d : ℕ} (h : 2 ^ (a + 1) * 3 ^ b = 2 ^ (c + 1) * 3 ^ d) :
    a = c ∧ b = d := by
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  simp only [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply] at h2 h3
  norm_num at h2 h3
  omega

lemma card_ge (x : ℝ) (k : ℕ) (hk : ((6 ^ k : ℕ) : ℝ) ≤ x) :
    k ^ 2 ≤ (Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := by
  classical
  let T : Finset ℕ :=
    (Finset.range k ×ˢ Finset.range k).image (fun p => 2 ^ (p.1 + 1) * 3 ^ p.2)
  have hT : T.card = k ^ 2 := by
    rw [Finset.card_image_of_injective _ ?_]
    · simp [sq]
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      obtain ⟨h1, h2⟩ := exps_inj h
      exact Prod.ext h1 h2
  have hfin : (Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).Finite := by
    apply Set.Finite.image
    apply (Set.finite_Iic ⌊x⌋₊).subset
    intro m hm
    exact Nat.le_floor hm.2
  have hsub : (T : Set ℕ) ⊆ Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x} := by
    intro v hv
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range] at hv
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hv
    refine ⟨2 ^ (a + 1) * 3 ^ (b + 1), ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩,
      totient_formula a b⟩
    have hle : 2 ^ (a + 1) * 3 ^ (b + 1) ≤ 6 ^ k := by
      calc 2 ^ (a + 1) * 3 ^ (b + 1) ≤ 2 ^ k * 3 ^ k :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
              (Nat.pow_le_pow_right (by norm_num) hb)
        _ = 6 ^ k := by rw [← mul_pow]; norm_num
    exact le_trans (by exact_mod_cast hle) hk
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hT] at h
  exact h

end OMA.Erdos417PartsIH1

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_i_R2.H1 := by
  show Tendsto (fun x : ℝ ↦ ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) /
    (Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  refine ⟨((6 ^ K : ℕ) : ℝ), fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hn6 : 6 ^ K ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn0 : ⌊x⌋₊ ≠ 0 := by
    have : 0 < 6 ^ K := by positivity
    omega
  have hkK : K ≤ Nat.log 6 ⌊x⌋₊ := Nat.le_log_of_pow_le (by norm_num) hn6
  have h6k : 6 ^ Nat.log 6 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 6 hn0
  have hlog2 : Nat.log 2 ⌊x⌋₊ < 3 * Nat.log 6 ⌊x⌋₊ + 3 := by
    apply Nat.log_lt_of_lt_pow hn0
    calc ⌊x⌋₊ < 6 ^ (Nat.log 6 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      _ ≤ 8 ^ (Nat.log 6 ⌊x⌋₊ + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (3 * Nat.log 6 ⌊x⌋₊ + 3) := by
        rw [show 3 * Nat.log 6 ⌊x⌋₊ + 3 = 3 * (Nat.log 6 ⌊x⌋₊ + 1) by ring, pow_mul]
        norm_num
  have hcard := OMA.Erdos417PartsIH1.card_ge x (Nat.log 6 ⌊x⌋₊)
    (le_trans (by exact_mod_cast h6k) (Nat.floor_le hx0))
  set k := Nat.log 6 ⌊x⌋₊ with hk
  set c := (Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard with hc
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK1.trans hkK
  have hcR : (k : ℝ) ^ 2 ≤ c := by exact_mod_cast hcard
  have hnum : (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 ≤ 3 * k + 3 := by
    have : Nat.log 2 ⌊x⌋₊ + 1 ≤ 3 * k + 3 := by omega
    exact_mod_cast this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) / c ≤ (3 * k + 3) / (k : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hcR
    _ ≤ 6 / k := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ 6 / K := div_le_div_of_nonneg_left (by norm_num) hK0 (by exact_mod_cast hkK)
    _ < ε := by
        rw [div_lt_iff₀ hK0]
        rw [div_lt_iff₀ hε] at hK
        linarith
