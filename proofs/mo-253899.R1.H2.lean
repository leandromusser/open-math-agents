import OMAReductions.R_mo_253899_R1

-- Step mo-253899.R1.H2: hypothesis H2 of reduction mo-253899.R1
-- Credit: @leandromusser

namespace OMA.P_mo_253899_R1_H2

open ArithmeticFunction

private def S (m j : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j + 1) % d = 0 then 1 else 0))

private def phiZ : ArithmeticFunction ℤ :=
  ⟨fun n => (n.totient : ℤ), by simp⟩

private lemma phiZ_isMultiplicative : phiZ.IsMultiplicative := by
  refine ⟨by simp [phiZ], fun {m n} h => ?_⟩
  simp [phiZ, Nat.totient_mul h]

private def Paf : ArithmeticFunction ℤ := phiZ * moebius

private lemma Paf_isMultiplicative : Paf.IsMultiplicative :=
  phiZ_isMultiplicative.mul isMultiplicative_moebius

private def P (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ)

private lemma P_eq_Paf (m : ℕ) : P m = Paf m := by
  simp only [P, Paf, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => phiZ a * moebius b)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [phiZ, mul_comm]

private lemma P_mul {a b : ℕ} (h : a.Coprime b) : P (a * b) = P a * P b := by
  rw [P_eq_Paf, P_eq_Paf, P_eq_Paf]
  exact Paf_isMultiplicative.map_mul_of_coprime h

private lemma neg_one_pow_bounds (k : ℕ) : -1 ≤ (-1 : ℤ) ^ k ∧ (-1 : ℤ) ^ k ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma moebius_bounds (n : ℕ) : -1 ≤ moebius n ∧ moebius n ≤ 1 := by
  by_cases h : Squarefree n
  · rw [moebius_apply_of_squarefree h]
    exact neg_one_pow_bounds _
  · rw [moebius_eq_zero_of_not_squarefree h]
    omega

private lemma moebius_prime_pow_zero {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) :
    moebius (q ^ k) = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hsf
  have hdvd : q * q ∣ q ^ k := by
    rw [← sq]
    exact pow_dvd_pow q hk
  exact hq.not_isUnit (hsf q hdvd)

private lemma P_prime_pow {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    P (q ^ a) = ((q ^ a).totient : ℤ) - ((q ^ (a - 1)).totient : ℤ) := by
  unfold P
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hsub : ∀ i ∈ Finset.range (a + 1),
      moebius (q ^ a / q ^ i) * ((q ^ i).totient : ℤ) =
        if i = a then ((q ^ a).totient : ℤ)
        else if i = a - 1 then -((q ^ (a - 1)).totient : ℤ)
        else 0 := by
    intro i hi
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hia hq.pos]
    by_cases h1 : i = a
    · subst h1; simp
    · by_cases h2 : i = a - 1
      · subst h2
        have hsub1 : a - (a - 1) = 1 := by omega
        rw [if_neg h1, if_pos rfl, hsub1, pow_one, moebius_apply_prime hq]
        ring
      · rw [if_neg h1, if_neg h2]
        have hge2 : 2 ≤ a - i := by omega
        rw [moebius_prime_pow_zero hq hge2, zero_mul]
  rw [Finset.sum_congr rfl hsub]
  have ha_mem : a ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  have ha1_mem : a - 1 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
  have hne : a - 1 ≠ a := by omega
  rw [← Finset.add_sum_erase _ _ ha_mem, if_pos rfl]
  have herase : ∑ x ∈ (Finset.range (a + 1)).erase a,
      (if x = a then ((q ^ a).totient : ℤ)
       else if x = a - 1 then -((q ^ (a - 1)).totient : ℤ) else 0) =
      ∑ x ∈ (Finset.range (a + 1)).erase a,
        (if x = a - 1 then -((q ^ (a - 1)).totient : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.mem_erase.mp hx).1]
  rw [herase, Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨hne, ha1_mem⟩)]
  ring

private lemma P_prime {q : ℕ} (hq : q.Prime) : P q = (q : ℤ) - 2 := by
  have h := P_prime_pow hq (le_refl 1)
  simp only [pow_one, Nat.sub_self, pow_zero, Nat.totient_one, Nat.totient_prime hq] at h
  have hq1 : (1 : ℕ) ≤ q := hq.one_lt.le
  omega

private lemma P_prime_pow_ge_two {q a : ℕ} (hq : q.Prime) (ha : 2 ≤ a) :
    P (q ^ a) = (q : ℤ) ^ (a - 2) * ((q : ℤ) - 1) ^ 2 := by
  have h := P_prime_pow (a := a) hq (by omega)
  have h1 : (q ^ a).totient = q ^ (a - 1) * (q - 1) := Nat.totient_prime_pow hq (by omega)
  have h2 : (q ^ (a - 1)).totient = q ^ (a - 2) * (q - 1) := by
    have := Nat.totient_prime_pow hq (show 0 < a - 1 by omega)
    simpa [Nat.sub_sub] using this
  rw [h, h1, h2]
  have hq1 : (1 : ℕ) ≤ q := hq.one_lt.le
  have hpow : a - 1 = (a - 2) + 1 := by omega
  rw [hpow, pow_succ]
  push_cast [hq1]
  ring

private lemma P_prime_pow_pos_odd {q a : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (ha : 1 ≤ a) :
    1 ≤ P (q ^ a) := by
  by_cases ha1 : a = 1
  · subst ha1; rw [pow_one, P_prime hq]; omega
  · rw [P_prime_pow_ge_two hq (by omega)]
    have hq_pos : (1 : ℤ) ≤ (q : ℤ) ^ (a - 2) := one_le_pow₀ (by omega)
    have hsq : (4 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by nlinarith
    nlinarith

private lemma P_odd_pos : ∀ m : ℕ, Odd m → 1 ≤ P m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp [P]
    · have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq3 : 3 ≤ q := by
        have hq2 : 2 ≤ q := hq.two_le
        have hq_ne2 : q ≠ 2 := by
          intro h2q
          rw [h2q] at hq_dvd
          rcases hm with ⟨k, rfl⟩
          omega
        omega
      let a := m.factorization q
      have ha : 1 ≤ a := hq.factorization_pos_of_dvd hm0 hq_dvd
      let r := ordCompl[q] m
      have hmul : q ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hcop : (q ^ a).Coprime r := (Nat.coprime_ordCompl hq hm0).pow_left a
      have hr_lt : r < m := by
        have hqa_gt1 : 1 < q ^ a := one_lt_pow₀ hq.one_lt (by omega)
        have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; exact hm0 hmul.symm)
        nlinarith
      have hr_odd : Odd r := by
        rcases hm with ⟨k, hk⟩
        rw [Nat.odd_iff]
        by_contra h
        have h2r : 2 ∣ r := by omega
        have h2m : 2 ∣ m := dvd_trans h2r (by rw [← hmul]; exact dvd_mul_left r (q ^ a))
        omega
      rw [← hmul, P_mul hcop]
      have h1 : 1 ≤ P (q ^ a) := P_prime_pow_pos_odd hq hq3 ha
      have h2' : 1 ≤ P r := ih r hr_lt hr_odd
      nlinarith

private lemma P_ge_prime_pow_of_odd {m q : ℕ} (hm : Odd m) (hq : q.Prime) (hdvd : q ∣ m) :
    P (q ^ (m.factorization q)) ≤ P m := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  let a := m.factorization q
  let r := ordCompl[q] m
  have hmul : q ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hcop : (q ^ a).Coprime r := (Nat.coprime_ordCompl hq hm0).pow_left a
  have hr_odd : Odd r := by
    rcases hm with ⟨k, hk⟩
    rw [Nat.odd_iff]
    by_contra h
    have h2r : 2 ∣ r := by omega
    have h2m : 2 ∣ m := dvd_trans h2r (by rw [← hmul]; exact dvd_mul_left r (q ^ a))
    omega
  have ha : 1 ≤ a := hq.factorization_pos_of_dvd hm0 hdvd
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    have : q ≠ 2 := by intro h2q; rw [h2q] at hdvd; rcases hm with ⟨k, rfl⟩; omega
    omega
  have h1 : 1 ≤ P (q ^ a) := P_prime_pow_pos_odd hq hq3 ha
  have h2 : 1 ≤ P r := P_odd_pos r hr_odd
  change P (q ^ a) ≤ P m
  calc P (q ^ a) ≤ P (q ^ a) * P r := by nlinarith
    _ = P (q ^ a * r) := (P_mul hcop).symm
    _ = P m := by rw [hmul]

private lemma sum_dvd_indicator (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if k % d = 0 then 1 else 0)) =
      ∑ d ∈ k.divisors, if d ∣ m then moebius (m / d) * (d.totient : ℤ) else 0 := by
  have h1 : (∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if k % d = 0 then 1 else 0)) =
      ∑ d ∈ m.divisors.filter (fun d => d ∣ k), moebius (m / d) * (d.totient : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Nat.dvd_iff_mod_eq_zero]
  have h2 : (∑ d ∈ k.divisors, if d ∣ m then moebius (m / d) * (d.totient : ℤ) else 0) =
      ∑ d ∈ k.divisors.filter (fun d => d ∣ m), moebius (m / d) * (d.totient : ℤ) := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdm, _⟩, hdk⟩; exact ⟨⟨hdk, hk.ne'⟩, hdm⟩
  · rintro ⟨⟨hdk, _⟩, hdm⟩; exact ⟨⟨hdm, hm.ne'⟩, hdk⟩

private lemma mod_eq_one_mod_iff (j d : ℕ) (hj : 1 ≤ j) (hd : 0 < d) :
    j % d = 1 % d ↔ d ∣ j - 1 := by
  constructor
  · intro h
    by_cases hd1 : d = 1
    · subst hd1; exact one_dvd _
    · have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1d] at h
      have hdiv := Nat.div_add_mod j d
      rw [Nat.dvd_iff_mod_eq_zero]
      have : j - 1 = d * (j / d) := by omega
      rw [this, Nat.mul_mod_right]
  · intro h
    rcases h with ⟨q, hq⟩
    have hj_eq : j = d * q + 1 := by omega
    rw [hj_eq, Nat.mul_add_mod]

private lemma S_one_formula (m : ℕ) (hm : 0 < m) :
    S m 1 = P m + moebius m + (if 2 ∣ m then moebius (m / 2) else 0) := by
  unfold S P
  simp only [mul_add, Finset.sum_add_distrib, if_true, mul_one]
  rw [add_assoc]
  congr 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, sum_dvd_indicator m 2 hm (by decide)]
  have hd2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hd2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp [Nat.totient_one, Nat.totient_two]

private lemma S_two_formula (m : ℕ) (hm : 0 < m) :
    S m 2 = 2 * moebius m + (if 3 ∣ m then 2 * moebius (m / 3) else 0) := by
  unfold S
  simp only [mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) *
      (if 2 % d = 1 % d then 1 else 0)) =
      ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 1 % d = 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    simp only [mod_eq_one_mod_iff 2 d (by decide) hd_pos, ← Nat.dvd_iff_mod_eq_zero]
  rw [hfirst, sum_dvd_indicator m 1 hm (by decide),
      show (2 + 1 : ℕ) = 3 by rfl, sum_dvd_indicator m 3 hm (by decide)]
  have hd1 : (1 : ℕ).divisors = {1} := by decide
  have hd3 : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hd1, hd3, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  have ht3 : (3 : ℕ).totient = 2 := by decide
  simp only [one_dvd, if_true, Nat.div_one, Nat.totient_one, Nat.cast_one, mul_one, ht3]
  split_ifs <;> ring

private lemma S_four_sub_two (m : ℕ) (hm : 0 < m) :
    S m 4 - S m 2 = if 5 ∣ m then 4 * moebius (m / 5) else 0 := by
  have hS4 : S m 4 = 2 * moebius m + (if 3 ∣ m then 2 * moebius (m / 3) else 0) +
      (if 5 ∣ m then 4 * moebius (m / 5) else 0) := by
    unfold S
    simp only [mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) *
        (if 4 % d = 1 % d then 1 else 0)) =
        ∑ d ∈ m.divisors, moebius (m / d) * (d.totient : ℤ) * (if 3 % d = 0 then 1 else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      simp only [mod_eq_one_mod_iff 4 d (by decide) hd_pos, ← Nat.dvd_iff_mod_eq_zero]
    rw [hfirst, sum_dvd_indicator m 3 hm (by decide),
        show (4 + 1 : ℕ) = 5 by rfl, sum_dvd_indicator m 5 hm (by decide)]
    have hd3 : (3 : ℕ).divisors = {1, 3} := by decide
    have hd5 : (5 : ℕ).divisors = {1, 5} := by decide
    rw [hd3, hd5, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]
    have ht3 : (3 : ℕ).totient = 2 := by decide
    have ht5 : (5 : ℕ).totient = 4 := by decide
    simp only [one_dvd, if_true, Nat.div_one, Nat.totient_one, Nat.cast_one, mul_one, ht3, ht5]
    split_ifs <;> ring
  rw [hS4, S_two_formula m hm]
  ring

private lemma S_two_bounds (m : ℕ) (hm : 0 < m) : -2 ≤ S m 2 ∧ S m 2 ≤ 2 := by
  rw [S_two_formula m hm]
  by_cases h3 : 3 ∣ m
  · rw [if_pos h3]
    by_cases h9 : 9 ∣ m
    · have hmu : moebius m = 0 := by
        apply moebius_eq_zero_of_not_squarefree
        intro hsf
        exact (by decide : ¬ IsUnit (3 : ℕ)) (hsf 3 (by simpa using h9))
      rw [hmu]
      have hb := moebius_bounds (m / 3)
      omega
    · have hcop : (3 : ℕ).Coprime (m / 3) := by
        refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
        intro h3'
        apply h9
        have : 3 * 3 ∣ 3 * (m / 3) := Nat.mul_dvd_mul_left 3 h3'
        simpa [Nat.mul_div_cancel' h3] using this
      have hmu : moebius m = -moebius (m / 3) := by
        calc moebius m = moebius (3 * (m / 3)) := by rw [Nat.mul_div_cancel' h3]
          _ = moebius 3 * moebius (m / 3) := isMultiplicative_moebius.map_mul_of_coprime hcop
          _ = -moebius (m / 3) := by rw [moebius_apply_prime (by decide)]; ring
      rw [hmu]; omega
  · rw [if_neg h3]
    have hb := moebius_bounds m
    omega

private lemma case_four_dvd {m : ℕ} (hm : 7 ≤ m) (h4 : 4 ∣ m) : S m 1 ≠ 0 := by
  rw [S_one_formula m (by omega)]
  have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) h4
  rw [if_pos h2]
  have hmu_m : moebius m = 0 := by
    apply moebius_eq_zero_of_not_squarefree
    intro hsf
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 (by simpa using h4))
  rw [hmu_m, add_zero]
  let a := m.factorization 2
  let k := ordCompl[2] m
  have hp2 : Nat.Prime 2 := by decide
  have ha : 2 ≤ a :=
    (hp2.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mp (show 2 ^ 2 ∣ m from h4)
  have hmul : 2 ^ a * k = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hcop : (2 ^ a).Coprime k := (Nat.coprime_ordCompl hp2 (by omega)).pow_left a
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    by_contra h
    have h2k : 2 ∣ k := by omega
    have hcop2 : (2 : ℕ).Coprime k := Nat.coprime_ordCompl hp2 (by omega)
    exact (by decide : ¬ (2 : ℕ) ∣ 1) (Nat.dvd_gcd (dvd_refl 2) h2k |>.trans (by rw [hcop2.gcd_eq_one]))
  have hPm : P m = (2 : ℤ) ^ (a - 2) * P k := by
    rw [← hmul, P_mul hcop, P_prime_pow_ge_two hp2 ha]
    ring
  have hPk : 1 ≤ P k := P_odd_pos k hk_odd
  by_cases ha3 : 3 ≤ a
  · have h8 : 8 ∣ m := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (show 2 ^ 3 ∣ 2 ^ a from pow_dvd_pow 2 ha3) k
    have h4m2 : 4 ∣ m / 2 := by omega
    have hmu2 : moebius (m / 2) = 0 := by
      apply moebius_eq_zero_of_not_squarefree
      intro hsf
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 (by simpa using h4m2))
    rw [hmu2, add_zero, hPm]
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ (a - 2) := one_le_pow₀ (by norm_num)
    nlinarith
  · have ha2 : a = 2 := by omega
    have hm4k : m = 4 * k := by rw [← hmul, ha2]; norm_num
    have hm2 : m / 2 = 2 * k := by omega
    have hcop2k : (2 : ℕ).Coprime k := Nat.coprime_ordCompl hp2 (by omega)
    have hmu2 : moebius (m / 2) = -moebius k := by
      rw [hm2, isMultiplicative_moebius.map_mul_of_coprime hcop2k, moebius_apply_prime hp2]
      ring
    rw [hPm, ha2, Nat.sub_self, pow_zero, one_mul, hmu2]
    have hk3 : 3 ≤ k := by
      rcases hk_odd with ⟨t, ht⟩
      omega
    by_cases hkeq3 : k = 3
    · rw [hkeq3]
      have hP3 : P 3 = 1 := by rw [P_prime (by decide)]; norm_num
      have hm3 : moebius 3 = -1 := moebius_apply_prime (by decide)
      omega
    · have hPk3 : 3 ≤ P k := by
        by_cases h9 : 9 ∣ k
        · have h3_dvd : 3 ∣ k := dvd_trans (by decide : 3 ∣ 9) h9
          have hp3 : Nat.Prime 3 := by decide
          have hv3 : 2 ≤ k.factorization 3 :=
            (hp3.pow_dvd_iff_le_factorization (by omega)).mp (show 3 ^ 2 ∣ k from h9)
          have hge := P_ge_prime_pow_of_odd hk_odd hp3 h3_dvd
          rw [P_prime_pow_ge_two hp3 hv3] at hge
          have hpow : (1 : ℤ) ≤ (3 : ℤ) ^ (k.factorization 3 - 2) := one_le_pow₀ (by norm_num)
          norm_num at hge
          nlinarith
        · have hne3 : ordCompl[3] k ≠ 1 := by
            intro h1
            have hmul3 : 3 ^ (k.factorization 3) * ordCompl[3] k = k :=
              Nat.ordProj_mul_ordCompl_eq_self k 3
            rw [h1, mul_one] at hmul3
            have hv : k.factorization 3 ≤ 1 := by
              by_contra hgt
              apply h9
              rw [← hmul3]
              exact show 3 ^ 2 ∣ 3 ^ k.factorization 3 from pow_dvd_pow 3 (by omega)
            interval_cases (k.factorization 3) <;> omega
          let r := ordCompl[3] k
          let q := r.minFac
          have hq : q.Prime := Nat.minFac_prime hne3
          have hq_r : q ∣ r := Nat.minFac_dvd r
          have hq_k : q ∣ k := dvd_trans hq_r (Nat.ordCompl_dvd k 3)
          have hq_ne2 : q ≠ 2 := by
            intro h2q; rw [h2q] at hq_k; rcases hk_odd with ⟨t, ht⟩; omega
          have hq_ne3 : q ≠ 3 := by
            intro h3q; rw [h3q] at hq_r
            have hcop3 : (3 : ℕ).Coprime r := Nat.coprime_ordCompl (by decide : Nat.Prime 3) (by omega)
            exact (by decide : ¬ (3 : ℕ) ∣ 1) (Nat.dvd_gcd (dvd_refl 3) hq_r |>.trans (by rw [hcop3.gcd_eq_one]))
          have hq5 : 5 ≤ q := by
            have := hq.two_le
            have hq4 : q ≠ 4 := fun h => by rw [h] at hq; exact (by decide : ¬ Nat.Prime 4) hq
            omega
          have hge := P_ge_prime_pow_of_odd hk_odd hq hq_k
          have haq : 1 ≤ k.factorization q := hq.factorization_pos_of_dvd (by omega) hq_k
          by_cases haq1 : k.factorization q = 1
          · rw [haq1, pow_one, P_prime hq] at hge; omega
          · rw [P_prime_pow_ge_two hq (by omega)] at hge
            have hpow : (1 : ℤ) ≤ (q : ℤ) ^ (k.factorization q - 2) := one_le_pow₀ (by omega)
            have hsq : (16 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := by nlinarith
            nlinarith
      have hmb := moebius_bounds k
      omega

private lemma P_val_3 : P 3 = 1 := by rw [P_prime (by decide)]; norm_num
private lemma P_val_5 : P 5 = 3 := by rw [P_prime (by decide)]; norm_num
private lemma P_val_7 : P 7 = 5 := by rw [P_prime (by decide)]; norm_num
private lemma P_val_9 : P 9 = 4 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, P_prime_pow_ge_two (by decide) (le_refl 2)]; norm_num

private lemma P_odd_ge_six_or_small {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    6 ≤ P m ∨ m = 7 ∨ m = 9 ∨ m = 15 ∨ m = 21 := by
  by_contra h
  push Not at h
  obtain ⟨hP, hm7, hm9, hm15, hm21⟩ := h
  have hm0 : m ≠ 0 := by omega
  have hno_big : ∀ q : ℕ, q.Prime → q ∣ m → q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hq hqd
    have hq2 := hq.two_le
    have hq_ne2 : q ≠ 2 := by intro h2q; rw [h2q] at hqd; rcases hodd with ⟨t, rfl⟩; omega
    by_contra hnot
    push Not at hnot
    have hq11 : 11 ≤ q := by
      have : q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; rw [heq] at hq; exact (by decide : ¬ Nat.Prime _) hq)
      omega
    have hge := P_ge_prime_pow_of_odd hodd hq hqd
    have ha : 1 ≤ m.factorization q := hq.factorization_pos_of_dvd hm0 hqd
    by_cases ha1 : m.factorization q = 1
    · rw [ha1, pow_one, P_prime hq] at hge; omega
    · rw [P_prime_pow_ge_two hq (by omega)] at hge
      have hpow : (1 : ℤ) ≤ (q : ℤ) ^ (m.factorization q - 2) := one_le_pow₀ (by omega)
      nlinarith
  have hv3 : m.factorization 3 ≤ 2 := by
    by_contra hgt
    have hp3 : Nat.Prime 3 := by decide
    have h3d : 3 ∣ m := hp3.dvd_iff_one_le_factorization hm0 |>.mpr (by omega)
    have hge := P_ge_prime_pow_of_odd hodd hp3 h3d
    rw [P_prime_pow_ge_two hp3 (by omega)] at hge
    have hpow : (3 : ℤ) ≤ (3 : ℤ) ^ (m.factorization 3 - 2) := by
      have h1 : 1 ≤ m.factorization 3 - 2 := by omega
      calc (3 : ℤ) = (3 : ℤ) ^ 1 := by ring
        _ ≤ (3 : ℤ) ^ (m.factorization 3 - 2) := pow_le_pow_right₀ (by norm_num) h1
    norm_num at hge
    nlinarith
  have hv5 : m.factorization 5 ≤ 1 := by
    by_contra hgt
    have hp5 : Nat.Prime 5 := by decide
    have h5d : 5 ∣ m := hp5.dvd_iff_one_le_factorization hm0 |>.mpr (by omega)
    have hge := P_ge_prime_pow_of_odd hodd hp5 h5d
    rw [P_prime_pow_ge_two hp5 (by omega)] at hge
    have hpow : (1 : ℤ) ≤ (5 : ℤ) ^ (m.factorization 5 - 2) := one_le_pow₀ (by norm_num)
    norm_num at hge
    nlinarith
  have hv7 : m.factorization 7 ≤ 1 := by
    by_contra hgt
    have hp7 : Nat.Prime 7 := by decide
    have h7d : 7 ∣ m := hp7.dvd_iff_one_le_factorization hm0 |>.mpr (by omega)
    have hge := P_ge_prime_pow_of_odd hodd hp7 h7d
    rw [P_prime_pow_ge_two hp7 (by omega)] at hge
    have hpow : (1 : ℤ) ≤ (7 : ℤ) ^ (m.factorization 7 - 2) := one_le_pow₀ (by norm_num)
    norm_num at hge
    nlinarith
  have hprod_eq : m = 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5) * 7 ^ (m.factorization 7) := by
    have hsub : m.factorization.support ⊆ ({3, 5, 7} : Finset ℕ) := by
      intro q hq
      have hq' := Nat.mem_primeFactors.mp (by rwa [Nat.support_factorization] at hq)
      rcases hno_big q hq'.1 hq'.2.1 with rfl | rfl | rfl <;> simp
    have hfac := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Finset.prod_subset hsub] at hfac
    · simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
        Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)),
        Finset.prod_singleton] at hfac
      linarith
    · intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx]
  set e3 := m.factorization 3
  set e5 := m.factorization 5
  set e7 := m.factorization 7
  have hP35 : P 35 = 15 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num, P_mul (by decide), P_val_5, P_val_7]; norm_num
  have hP45 : P 45 = 12 := by
    rw [show (45 : ℕ) = 9 * 5 by norm_num, P_mul (by decide), P_val_9, P_val_5]; norm_num
  have hP63 : P 63 = 20 := by
    rw [show (63 : ℕ) = 9 * 7 by norm_num, P_mul (by decide), P_val_9, P_val_7]; norm_num
  have hP105 : P 105 = 15 := by
    rw [show (105 : ℕ) = 3 * 35 by norm_num, P_mul (by decide), P_val_3, hP35]; norm_num
  have hP315 : P 315 = 60 := by
    rw [show (315 : ℕ) = 9 * 35 by norm_num, P_mul (by decide), P_val_9, hP35]; norm_num
  interval_cases e3 <;> interval_cases e5 <;> interval_cases e7 <;>
    norm_num at hprod_eq <;>
    (try omega) <;>
    (subst hprod_eq; omega)

private lemma case_odd {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    2 * (S m 1 - S m 2) * S m 1 - (S m 4 - S m 2) ^ 2 ≠ 0 := by
  have hm3 : moebius 3 = -1 := moebius_apply_prime (by decide)
  have hm5 : moebius 5 = -1 := moebius_apply_prime (by decide)
  have hm7 : moebius 7 = -1 := moebius_apply_prime (by decide)
  have hm9 : moebius 9 = 0 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    exact moebius_prime_pow_zero (by decide) (le_refl 2)
  have hm15 : moebius 15 = 1 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
        isMultiplicative_moebius.map_mul_of_coprime (by decide), hm3, hm5]; norm_num
  have hm21 : moebius 21 = 1 := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num,
        isMultiplicative_moebius.map_mul_of_coprime (by decide), hm3, hm7]; norm_num
  rcases P_odd_ge_six_or_small hm hodd with hP6 | rfl | rfl | rfl | rfl
  · have h2ndvd : ¬ 2 ∣ m := by rcases hodd with ⟨k, rfl⟩; omega
    have hS1 : S m 1 = P m + moebius m := by
      rw [S_one_formula m (by omega), if_neg h2ndvd, add_zero]
    have hmu := moebius_bounds m
    have hS2 := S_two_bounds m (by omega)
    have hS42 : (S m 4 - S m 2) ^ 2 ≤ 16 := by
      rw [S_four_sub_two m (by omega)]
      split_ifs
      · have hb := moebius_bounds (m / 5)
        nlinarith
      · norm_num
    nlinarith
  · rw [S_four_sub_two 7 (by decide), S_one_formula 7 (by decide), S_two_formula 7 (by decide)]
    simp only [show ¬ (2 : ℕ) ∣ 7 by decide, show ¬ (3 : ℕ) ∣ 7 by decide,
      show ¬ (5 : ℕ) ∣ 7 by decide, if_false, P_val_7, hm7]
    norm_num
  · rw [S_four_sub_two 9 (by decide), S_one_formula 9 (by decide), S_two_formula 9 (by decide)]
    simp only [show ¬ (2 : ℕ) ∣ 9 by decide, show (3 : ℕ) ∣ 9 by decide,
      show ¬ (5 : ℕ) ∣ 9 by decide, if_false, if_true, show (9 : ℕ) / 3 = 3 by decide,
      P_val_9, hm9, hm3]
    norm_num
  · have hP15 : P 15 = 3 := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, P_mul (by decide), P_val_3, P_val_5]; norm_num
    rw [S_four_sub_two 15 (by decide), S_one_formula 15 (by decide), S_two_formula 15 (by decide)]
    simp only [show ¬ (2 : ℕ) ∣ 15 by decide, show (3 : ℕ) ∣ 15 by decide,
      show (5 : ℕ) ∣ 15 by decide, if_false, if_true,
      show (15 : ℕ) / 3 = 5 by decide, show (15 : ℕ) / 5 = 3 by decide,
      hP15, hm15, hm5, hm3]
    norm_num
  · have hP21 : P 21 = 5 := by
      rw [show (21 : ℕ) = 3 * 7 by norm_num, P_mul (by decide), P_val_3, P_val_7]; norm_num
    rw [S_four_sub_two 21 (by decide), S_one_formula 21 (by decide), S_two_formula 21 (by decide)]
    simp only [show ¬ (2 : ℕ) ∣ 21 by decide, show (3 : ℕ) ∣ 21 by decide,
      show ¬ (5 : ℕ) ∣ 21 by decide, if_false, if_true,
      show (21 : ℕ) / 3 = 7 by decide, hP21, hm21, hm7]
    norm_num

theorem h2_proof : OMA.R_mo_253899_R1.H2 := by
  intro m hm
  exact ⟨fun h4 => case_four_dvd hm h4, fun hodd => case_odd hm hodd⟩

end OMA.P_mo_253899_R1_H2

theorem OMA.solution : OMA.R_mo_253899_R1.H2 := OMA.P_mo_253899_R1_H2.h2_proof
