import OMAReductions.R_oeis_a248008_R2
import Mathlib

/-!
# OEIS A248008: Prime-power merge witness

For `n = l ^ a * V * R` with prime `l ∤ V * R`, `gcd(V, R) = gcd(V, sigma 1 V) = 1`,
`sigma 1 V + (l - 1) * n = l ^ c * u` (`l ∤ u`), `gcd(sigma 1 (l ^ (a + c)), V) = 1`, and
`n < sigma 1 (l ^ (a + c)) * sigma 1 V`, setting `m = sigma 1 (l ^ (a + c)) * sigma 1 V - n`
yields `v_l(m) = c` and `gcd(m, V) = 1`, so `m * n = (l ^ (a + c) * V) * (m' * R)` is a
coprime factorization and `m + n = sigma 1 (l ^ (a + c) * V)` divides `sigma 1 (m * n)`.
-/

open ArithmeticFunction

private lemma mul_sigma_prime_pow {l : ℕ} (hl : l.Prime) (k : ℕ) :
    (l - 1) * sigma 1 (l ^ k) + 1 = l ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow hl]
  induction k with
  | zero =>
    have h1 : 1 ≤ l := hl.one_le
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    have h1 : 1 ≤ l := hl.one_le
    have h2 : l ^ (k + 1) + (l - 1) * l ^ (k + 1) = (1 + (l - 1)) * l ^ (k + 1) := by ring
    rw [h2, show 1 + (l - 1) = l by omega]
    rw [← pow_succ']

theorem OMA.solution : OMA.R_oeis_a248008_R2.H2 := by
  intro l a c u V R hl hlV hlR hVR hVsV hlu hcu hsV hlt
  let n := l ^ a * V * R
  let S := sigma 1 (l ^ (a + c)) * sigma 1 V
  let m := S - n
  have hmn : m + n = S := Nat.sub_add_cancel hlt.le
  refine ⟨m, by omega, ?_⟩
  change m + n ∣ sigma 1 (m * n)
  rw [hmn]
  -- Step 1: (l - 1) * m + l ^ c * u = l ^ (a + c + 1) * sigma 1 V
  have hgeom : (l - 1) * sigma 1 (l ^ (a + c)) + 1 = l ^ (a + c + 1) :=
    mul_sigma_prime_pow hl (a + c)
  have hkey : (l - 1) * m + l ^ c * u = l ^ (a + c + 1) * sigma 1 V := by
    have h1 : (l - 1) * (m + n) + sigma 1 V = l ^ (a + c + 1) * sigma 1 V := by
      rw [hmn]
      calc (l - 1) * (sigma 1 (l ^ (a + c)) * sigma 1 V) + sigma 1 V
          = ((l - 1) * sigma 1 (l ^ (a + c)) + 1) * sigma 1 V := by ring
        _ = l ^ (a + c + 1) * sigma 1 V := by rw [hgeom]
    have h2 : (l - 1) * m + (sigma 1 V + (l - 1) * n) = (l - 1) * (m + n) + sigma 1 V := by ring
    rw [← hcu, h2, h1]
  -- Step 2: l ^ c ∣ m, write m = l ^ c * m' and show ¬ l ∣ m'
  have hcop_l_sub : Nat.Coprime l (l - 1) := by
    have h1 : 1 ≤ l := hl.one_le
    rw [show l = (l - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hcop_lc_sub : Nat.Coprime (l ^ c) (l - 1) := hcop_l_sub.pow_left c
  have hlc_dvd_lm : l ^ c ∣ (l - 1) * m := by
    have hdiv_rhs : l ^ c ∣ l ^ (a + c + 1) * sigma 1 V := by
      have : l ^ (a + c + 1) = l ^ c * l ^ (a + 1) := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc]
      exact dvd_mul_right _ _
    have hdiv_u : l ^ c ∣ l ^ c * u := dvd_mul_right _ _
    have := (Nat.dvd_add_left hdiv_u).mp (hkey.symm ▸ hdiv_rhs)
    exact this
  have hlc_dvd_m : l ^ c ∣ m := hcop_lc_sub.dvd_of_dvd_mul_left hlc_dvd_lm
  obtain ⟨m', hm'⟩ := hlc_dvd_m
  have hlm'_ndvd : ¬ l ∣ m' := by
    intro hlm'
    have hlc_pos : 0 < l ^ c := pow_pos hl.pos c
    have hkey' : l ^ c * ((l - 1) * m' + u) = l ^ c * (l ^ (a + 1) * sigma 1 V) := by
      have hpow : l ^ (a + c + 1) = l ^ c * l ^ (a + 1) := by rw [← pow_add]; congr 1; omega
      calc l ^ c * ((l - 1) * m' + u)
          = (l - 1) * (l ^ c * m') + l ^ c * u := by ring
        _ = (l - 1) * m + l ^ c * u := by rw [← hm']
        _ = l ^ (a + c + 1) * sigma 1 V := hkey
        _ = l ^ c * (l ^ (a + 1) * sigma 1 V) := by rw [hpow, mul_assoc]
    have heq : (l - 1) * m' + u = l ^ (a + 1) * sigma 1 V :=
      Nat.eq_of_mul_eq_mul_left hlc_pos hkey'
    have hl_rhs : l ∣ l ^ (a + 1) * sigma 1 V :=
      dvd_mul_of_dvd_left (dvd_pow_self l (Nat.succ_ne_zero a)) _
    have hl_left : l ∣ (l - 1) * m' := dvd_mul_of_dvd_right hlm' _
    exact hlu ((Nat.dvd_add_right hl_left).mp (heq.symm ▸ hl_rhs))
  -- Step 3: Nat.Coprime m V (hence Nat.Coprime m' V)
  have hcop_SV : Nat.Coprime S V := hsV.mul_left hVsV.symm
  have hV_dvd_n : V ∣ n := ⟨l ^ a * R, by dsimp [n]; ring⟩
  have hcop_mV : Nat.Coprime m V := by
    obtain ⟨k, hk⟩ := hV_dvd_n
    have h : Nat.Coprime (m + k * V) V := by
      rw [mul_comm, ← hk, hmn]
      exact hcop_SV
    exact (Nat.coprime_add_mul_right_left m V k).mp h
  have hcop_m'V : Nat.Coprime m' V :=
    hcop_mV.coprime_dvd_left ⟨l ^ c, by rw [hm', mul_comm]⟩
  -- Step 4: Coprime factorization m * n = (l ^ (a + c) * V) * (m' * R)
  have hfac : m * n = (l ^ (a + c) * V) * (m' * R) := by
    rw [hm']
    dsimp [n]
    rw [pow_add]
    ring
  have hcop_l_m' : Nat.Coprime l m' := hl.coprime_iff_not_dvd.mpr hlm'_ndvd
  have hcop_l_R : Nat.Coprime l R := hl.coprime_iff_not_dvd.mpr hlR
  have hcop_l_V : Nat.Coprime l V := hl.coprime_iff_not_dvd.mpr hlV
  have hcop_outer : Nat.Coprime (l ^ (a + c) * V) (m' * R) := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hcop_l_m'.mul_right hcop_l_R).pow_left (a + c)
    · exact hcop_m'V.symm.mul_right hVR
  have hcop_inner : Nat.Coprime (l ^ (a + c)) V := hcop_l_V.pow_left (a + c)
  rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop_outer,
    isMultiplicative_sigma.map_mul_of_coprime hcop_inner]
  exact dvd_mul_right S _
