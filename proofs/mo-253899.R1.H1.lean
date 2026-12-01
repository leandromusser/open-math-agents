import OMAReductions.R_mo_253899_R1

-- Step mo-253899.R1.H1: hypothesis H1 of reduction mo-253899.R1
-- Credit: @leandromusser

namespace OMA.P_mo_253899_R1_H1

open OMA.S_mo_253899
open Finset Filter Topology Complex Polynomial DirichletCharacter

private def level (n : ℕ) : ℕ := if n % 4 = 2 then n / 2 else n

private def S (m j : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (d.totient : ℤ) *
    ((if j % d = 1 % d then 1 else 0) + (if (j + 1) % d = 0 then 1 else 0))

private def delta (M N : Multiset ℕ) (j : ℕ) : ℤ :=
  (M.count j : ℤ) - (N.count j : ℤ)

/-! ### Part 1: Cyclotomic Galois conjugation of product relations -/

private lemma two_mul_cos_eq_exp_sum (θ : ℝ) :
    ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * I) + Complex.exp (-(θ * I)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  ring

private lemma exp_root_cos {L n a : ℕ} (hL : 0 < L) (hdvd : 2 * n ∣ L) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * I / L)
    let q : ℕ := L / (2 * n)
    (ζ ^ a) ^ q + (ζ ^ a) ^ (L - q) = ((2 * Real.cos ((a : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  intro ζ q
  have hq : 2 * n * q = L := Nat.mul_div_cancel' hdvd
  have hq_le : q ≤ L := Nat.div_le_self L (2 * n)
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at hq; omega
    exact Nat.cast_ne_zero.mpr this
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hq0 : (q : ℂ) ≠ 0 := by
    have : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; omega
    exact Nat.cast_ne_zero.mpr this
  have hζL : ζ ^ L = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have : (L : ℂ) * (2 * Real.pi * I / L) = 2 * Real.pi * I := by field_simp [hL0]
    rw [this, Complex.exp_two_pi_mul_I]
  have h1 : (ζ ^ a) ^ q = Complex.exp ((((a : ℝ) * Real.pi / n : ℝ) : ℂ) * I) := by
    dsimp [ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    have hqC : (2 : ℂ) * n * q = L := by exact_mod_cast hq
    push_cast
    rw [← hqC]
    field_simp [hn0, hq0]
  have h2 : (ζ ^ a) ^ (L - q) = Complex.exp (-((((a : ℝ) * Real.pi / n : ℝ) : ℂ) * I)) := by
    have hmul : (ζ ^ a) ^ (L - q) * (ζ ^ a) ^ q = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hq_le, ← pow_mul, mul_comm a L, pow_mul, hζL, one_pow]
    have hne : (ζ ^ a) ^ q ≠ 0 := by rw [h1]; exact Complex.exp_ne_zero _
    have hinv : (ζ ^ a) ^ (L - q) = ((ζ ^ a) ^ q)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [hinv, h1, ← Complex.exp_neg]
  rw [h1, h2, ← two_mul_cos_eq_exp_sum]

private lemma cos_pi_mul_ne_zero {n a : ℕ} (hn : 4 ≤ n) (hcop : a.Coprime (2 * n)) :
    2 * Real.cos ((a : ℝ) * Real.pi / n) ≠ 0 := by
  intro h0
  have hc : Real.cos ((a : ℝ) * Real.pi / n) = 0 := by linarith
  rw [Real.cos_eq_zero_iff] at hc
  rcases hc with ⟨k, hk⟩
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (2 * a : ℝ) = ((2 * k + 1 : ℤ) : ℝ) * n := by
    have h1 : (a : ℝ) * Real.pi / n = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by
      push_cast; linarith
    have h2 : ((a : ℝ) / n) * Real.pi = (((2 * k + 1 : ℤ) : ℝ) / 2) * Real.pi := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h1]
    have h3 : (a : ℝ) / n = ((2 * k + 1 : ℤ) : ℝ) / 2 := mul_right_cancel₀ hpi h2
    field_simp [hn0] at h3
    linarith
  have hint : (2 * (a : ℤ)) = (2 * k + 1) * (n : ℤ) := by exact_mod_cast hrat
  have hdvd : (n : ℤ) ∣ 2 * (a : ℤ) := ⟨2 * k + 1, by linarith⟩
  have hdvd_nat : n ∣ 2 * a := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hcop_n : a.Coprime n := hcop.coprime_dvd_right (dvd_mul_left n 2)
  have hn2 : n ∣ 2 := (hcop_n.symm).dvd_of_dvd_mul_right hdvd_nat
  have hle := Nat.le_of_dvd (by decide) hn2
  omega

private lemma multiset_map_prod_eval {L : ℕ} (M : Multiset ℕ) (z : ℂ) :
    Polynomial.aeval z (M.map (fun n => (X ^ (L / (2 * n)) + X ^ (L - L / (2 * n)) : ℚ[X]))).prod =
      (M.map (fun n => z ^ (L / (2 * n)) + z ^ (L - L / (2 * n)))).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, map_add, map_pow, aeval_X]

private lemma galois_prod_eq {M N : Multiset ℕ} {L : ℕ} (hL : 0 < L)
    (hML : ∀ n ∈ M, 2 * n ∣ L) (hNL : ∀ n ∈ N, 2 * n ∣ L)
    (hprod : prod M = prod N) {a : ℕ} (ha : a.Coprime L) :
    (M.map (fun n : ℕ => 2 * Real.cos ((a : ℝ) * Real.pi / (n : ℝ)))).prod =
      (N.map (fun n : ℕ => 2 * Real.cos ((a : ℝ) * Real.pi / (n : ℝ)))).prod := by
  have : NeZero L := ⟨hL.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / L)
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L hL.ne'
  let P : ℚ[X] :=
    (M.map (fun n => (X ^ (L / (2 * n)) + X ^ (L - L / (2 * n)) : ℚ[X]))).prod -
    (N.map (fun n => (X ^ (L / (2 * n)) + X ^ (L - L / (2 * n)) : ℚ[X]))).prod
  have heval : ∀ b : ℕ, Polynomial.aeval (ζ ^ b) P =
      ((M.map (fun n : ℕ => 2 * Real.cos ((b : ℝ) * Real.pi / (n : ℝ)))).prod : ℂ) -
      ((N.map (fun n : ℕ => 2 * Real.cos ((b : ℝ) * Real.pi / (n : ℝ)))).prod : ℂ) := by
    intro b
    simp only [P, map_sub, multiset_map_prod_eval]
    have hMmap : M.map (fun n : ℕ => (ζ ^ b) ^ (L / (2 * n)) + (ζ ^ b) ^ (L - L / (2 * n))) =
        (M.map (fun n : ℕ => 2 * Real.cos ((b : ℝ) * Real.pi / (n : ℝ)))).map Complex.ofRealHom := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun n hn => ?_
      exact exp_root_cos hL (hML n hn)
    have hNmap : N.map (fun n : ℕ => (ζ ^ b) ^ (L / (2 * n)) + (ζ ^ b) ^ (L - L / (2 * n))) =
        (N.map (fun n : ℕ => 2 * Real.cos ((b : ℝ) * Real.pi / (n : ℝ)))).map Complex.ofRealHom := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun n hn => ?_
      exact exp_root_cos hL (hNL n hn)
    rw [hMmap, hNmap, ← map_multiset_prod Complex.ofRealHom, ← map_multiset_prod Complex.ofRealHom]
    rfl
  have hP0 : Polynomial.aeval ζ P = 0 := by
    have h1 := heval 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    rw [h1]
    have hM1 : (M.map (fun n : ℕ => 2 * Real.cos (Real.pi / (n : ℝ)))).prod = prod M := rfl
    have hN1 : (N.map (fun n : ℕ => 2 * Real.cos (Real.pi / (n : ℝ)))).prod = prod N := rfl
    rw [hM1, hN1, hprod, sub_self]
  have hdvd : Polynomial.cyclotomic L ℚ ∣ P := by
    rw [hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hL)]
    exact minpoly.dvd ℚ ζ hP0
  rcases hdvd with ⟨Q, hQ⟩
  have hζa : IsPrimitiveRoot (ζ ^ a) L := hζ.pow_of_coprime a ha
  have hcyc0 : Polynomial.aeval (ζ ^ a) (Polynomial.cyclotomic L ℚ) = 0 := by
    have hroot : (Polynomial.cyclotomic L ℂ).IsRoot (ζ ^ a) := hζa.isRoot_cyclotomic hL
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic L (algebraMap ℚ ℂ),
        Polynomial.eval_map, ← Polynomial.aeval_def] at hroot
    exact hroot
  have hPa0 : Polynomial.aeval (ζ ^ a) P = 0 := by
    rw [hQ, map_mul, hcyc0, zero_mul]
  rw [heval a] at hPa0
  exact Complex.ofReal_injective (sub_eq_zero.mp hPa0)

private lemma log_abs_multiset_prod (M : Multiset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ M, f n ≠ 0) :
    Real.log |(M.map f).prod| = (M.map (fun n => Real.log |f n|)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn : f n ≠ 0 := hf n (by simp)
    have hs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (by simp [hx])
    have hsprod : (s.map f).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨x, hx, hfx⟩
      exact hs x hx hfx
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, abs_mul]
    rw [Real.log_mul (abs_ne_zero.mpr hn) (abs_ne_zero.mpr hsprod), ih hs]

private lemma multiset_map_sum_toFinset (M : Multiset ℕ) (g : ℕ → ℝ) (S : Finset ℕ)
    (hsub : M.toFinset ⊆ S) :
    (M.map g).sum = ∑ n ∈ S, (M.count n : ℝ) * g n := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have haS : a ∈ S := hsub (by simp)
    have hsS : s.toFinset ⊆ S := fun x hx => hsub (by simp [Multiset.mem_toFinset.mp hx])
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih hsS]
    have hcount : ∀ n ∈ S, ((a ::ₘ s).count n : ℝ) * g n =
        (if n = a then g a else 0) + (s.count n : ℝ) * g n := by
      intro n _
      by_cases hna : n = a
      · subst hna; simp [Multiset.count_cons_self]; ring
      · simp [Multiset.count_cons_of_ne hna, hna]
    rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos haS]

private lemma galois_log_sum_zero {M N : Multiset ℕ} {L : ℕ} (hL : 0 < L)
    (hM4 : ∀ n ∈ M, 4 ≤ n) (hN4 : ∀ n ∈ N, 4 ≤ n)
    (hML : ∀ n ∈ M, 2 * n ∣ L) (hNL : ∀ n ∈ N, 2 * n ∣ L)
    (hprod : prod M = prod N) {a : ℕ} (ha : a.Coprime L) :
    ∑ n ∈ (M + N).toFinset, (delta M N n : ℝ) * Real.log |2 * Real.cos ((a : ℝ) * Real.pi / n)| = 0 := by
  have heq := galois_prod_eq hL hML hNL hprod ha
  have hlog := congrArg (fun x : ℝ => Real.log |x|) heq
  rw [log_abs_multiset_prod M (fun n : ℕ => 2 * Real.cos ((a : ℝ) * Real.pi / (n : ℝ)))
        (fun n hn => cos_pi_mul_ne_zero (hM4 n hn) (ha.coprime_dvd_right (hML n hn))),
      log_abs_multiset_prod N (fun n : ℕ => 2 * Real.cos ((a : ℝ) * Real.pi / (n : ℝ)))
        (fun n hn => cos_pi_mul_ne_zero (hN4 n hn) (ha.coprime_dvd_right (hNL n hn)))] at hlog
  have hMsub : M.toFinset ⊆ (M + N).toFinset := by intro x hx; simp [Multiset.mem_toFinset.mp hx]
  have hNsub : N.toFinset ⊆ (M + N).toFinset := by intro x hx; simp [Multiset.mem_toFinset.mp hx]
  rw [multiset_map_sum_toFinset M _ _ hMsub, multiset_map_sum_toFinset N _ _ hNsub] at hlog
  have hsub : ∑ n ∈ (M + N).toFinset, (delta M N n : ℝ) * Real.log |2 * Real.cos ((a : ℝ) * Real.pi / n)| =
      (∑ n ∈ (M + N).toFinset, (M.count n : ℝ) * Real.log |2 * Real.cos ((a : ℝ) * Real.pi / n)|) -
      (∑ n ∈ (M + N).toFinset, (N.count n : ℝ) * Real.log |2 * Real.cos ((a : ℝ) * Real.pi / n)|) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [delta]; ring
  rw [hsub, hlog, sub_self]

/-! ### Part 2: Universal Abel summation and nonvanishing of log-sine character sums -/

private lemma abel_tail_bound {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ N : ℕ, ‖∑ k ∈ Finset.Icc 1 N, c k‖ ≤ B)
    {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw_anti : Antitone w) {M N : ℕ} (hMN : M ≤ N) :
    ‖∑ k ∈ Finset.Ioc M N, c k * (w k : ℂ)‖ ≤ 2 * B * w (M + 1) := by
  let A : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, c k
  have hA0 : ∀ n, ‖A n‖ ≤ B := hA
  have hdiff : ∀ k : ℕ, 1 ≤ k → c k = A k - A (k - 1) := by
    intro k hk
    dsimp [A]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp
  by_cases hEq : M = N
  · subst hEq
    simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw0 _)
  · have hlt : M < N := lt_of_le_of_ne hMN hEq
    -- Summation by parts identity for M < N
    have hsbp : ∑ k ∈ Finset.Ioc M N, c k * (w k : ℂ) =
        A N * (w N : ℂ) - A M * (w (M + 1) : ℂ) +
        ∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ) := by
      induction N, hlt using Nat.le_induction with
      | base =>
        have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
            hdiff (M + 1) (by omega), Nat.add_sub_cancel]
        ring
      | succ n hMn ih =>
        have hIoc : Finset.Ioc M (n + 1) = insert (n + 1) (Finset.Ioc M n) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (M + 1) (n + 1) = insert n (Finset.Ico (M + 1) n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hn1 : n + 1 ∉ Finset.Ioc M n := by simp
        have hn2 : n ∉ Finset.Ico (M + 1) n := by simp
        rw [hIoc, Finset.sum_insert hn1, ih (by omega) (by omega), hIco, Finset.sum_insert hn2,
            hdiff (n + 1) (by omega), Nat.add_sub_cancel]
        simp only [Complex.ofReal_sub]
        ring
    rw [hsbp]
    have h1 : ‖A N * (w N : ℂ)‖ ≤ B * w N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 N)]
      exact mul_le_mul_of_nonneg_right (hA0 N) (hw0 N)
    have h2 : ‖A M * (w (M + 1) : ℂ)‖ ≤ B * w (M + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 (M + 1))]
      exact mul_le_mul_of_nonneg_right (hA0 M) (hw0 (M + 1))
    have h3 : ‖∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        B * (w (M + 1) - w N) := by
      calc ‖∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ)‖
          ≤ ∑ k ∈ Finset.Ico (M + 1) N, ‖A k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico (M + 1) N, B * (w k - w (k + 1)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hdw : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti (Nat.le_succ k))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdw]
            exact mul_le_mul_of_nonneg_right (hA0 k) hdw
        _ = B * ∑ k ∈ Finset.Ico (M + 1) N, (w k - w (k + 1)) := (Finset.mul_sum _ _ _).symm
        _ = B * (w (M + 1) - w N) := by
            congr 1
            have htel : ∀ m, M + 1 ≤ m → ∑ k ∈ Finset.Ico (M + 1) m, (w k - w (k + 1)) = w (M + 1) - w m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ihm =>
                have : Finset.Ico (M + 1) (m + 1) = insert m (Finset.Ico (M + 1) m) := by
                  ext x; simp; omega
                rw [this, Finset.sum_insert (by simp), ihm]; ring
            exact htel N hlt
    have htri : ‖A N * (w N : ℂ) - A M * (w (M + 1) : ℂ) +
        ∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ)‖ ≤
        ‖A N * (w N : ℂ)‖ + ‖A M * (w (M + 1) : ℂ)‖ +
        ‖∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := by
      calc _ ≤ ‖A N * (w N : ℂ) - A M * (w (M + 1) : ℂ)‖ +
              ‖∑ k ∈ Finset.Ico (M + 1) N, A k * ((w k - w (k + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ (‖A N * (w N : ℂ)‖ + ‖A M * (w (M + 1) : ℂ)‖) + _ := by
              gcongr; exact norm_sub_le _ _
    linarith

private lemma tendsto_of_uniform_tail {c : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ N : ℕ, ‖∑ k ∈ Finset.Icc 1 N, c k‖ ≤ B)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {W : ι → ℕ → ℝ} {F : ι → ℂ} {L : ℂ}
    (hW0 : ∀ i k, 0 ≤ W i k)
    (hW_anti : ∀ i, Antitone (W i))
    (hW_le : ∀ i k, 1 ≤ k → W i k ≤ 1 / (k : ℝ))
    (hW_lim : ∀ k, 1 ≤ k → Tendsto (fun i => W i k) l (𝓝 (1 / (k : ℝ))))
    (hF_sum : ∀ i, Tendsto (fun N => ∑ k ∈ Finset.Icc 1 N, c k * (W i k : ℂ)) atTop (𝓝 (F i)))
    (hF_lim : Tendsto F l (𝓝 L)) :
    Tendsto (fun N => ∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (6 * B / ε)
  refine ⟨M, fun N hMN => ?_⟩
  have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have htail_bound : 2 * B * (1 / ((M + 1 : ℕ) : ℝ)) < ε / 3 := by
    have h1 : 6 * B < ε * (M + 1 : ℕ) := by
      have h2 := (div_lt_iff₀ hε).mp hM
      push_cast; linarith
    rw [mul_one_div, div_lt_iff₀ hMpos]
    linarith
  have hN_sub : ‖(∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) -
      (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))‖ ≤ 2 * B * (1 / ((M + 1 : ℕ) : ℝ)) := by
    have hsplit : (∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) -
        (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) =
        ∑ k ∈ Finset.Ioc M N, c k * ((if k = 0 then (1 : ℝ) else 1 / (k : ℝ)) : ℂ) := by
      have hU : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hD : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy; omega
      rw [hU, Finset.sum_union hD, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
      simp [hk0, div_eq_mul_inv]
    rw [hsplit]
    let w : ℕ → ℝ := fun k => if k = 0 then 1 else 1 / (k : ℝ)
    have hw0 : ∀ k, 0 ≤ w k := by intro k; dsimp [w]; split_ifs <;> positivity
    have hw_anti : Antitone w := by
      intro a b hab
      dsimp [w]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; simp
        · simp only [↓reduceIte, hb]
          have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (by omega)
          exact (div_le_one (by positivity)).mpr hb1
      · have hb : b ≠ 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hab)
    have hb := abel_tail_bound hB hA hw0 hw_anti hMN
    have hwm : w (M + 1) = 1 / ((M + 1 : ℕ) : ℝ) := by simp [w]
    rw [hwm] at hb
    refine le_trans (le_of_eq ?_) hb
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [w]; split_ifs <;> simp
  have hF_tail : ∀ i, ‖F i - ∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)‖ ≤ 2 * B * (1 / ((M + 1 : ℕ) : ℝ)) := by
    intro i
    have htend : Tendsto (fun n => ‖(∑ k ∈ Finset.Icc 1 n, c k * (W i k : ℂ)) -
        (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ))‖) atTop
        (𝓝 ‖F i - ∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)‖) :=
      ((hF_sum i).sub_const _).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    have hsplit : (∑ k ∈ Finset.Icc 1 n, c k * (W i k : ℂ)) -
        (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) =
        ∑ k ∈ Finset.Ioc M n, c k * (W i k : ℂ) := by
      have hU : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Ioc M n := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hD : Disjoint (Finset.Icc 1 M) (Finset.Ioc M n) := by
        rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy; omega
      rw [hU, Finset.sum_union hD, add_sub_cancel_left]
    rw [hsplit]
    calc ‖∑ k ∈ Finset.Ioc M n, c k * (W i k : ℂ)‖
        ≤ 2 * B * W i (M + 1) := abel_tail_bound hB hA (hW0 i) (hW_anti i) hn
      _ ≤ 2 * B * (1 / ((M + 1 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (hW_le i (M + 1) (by omega)) (by linarith)
  have hfin_lim : Tendsto (fun i => ∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) l
      (𝓝 (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))) := by
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 : Tendsto (fun i => c k * (W i k : ℂ)) l (𝓝 (c k * ((1 / (k : ℝ) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hW_lim k hk1)).const_mul (c k)
    simpa [div_eq_mul_inv] using h1
  have hev1 : ∀ᶠ i in l, ‖F i - L‖ < ε / 6 := by
    have := Metric.tendsto_nhds.mp hF_lim (ε / 6) (by linarith)
    filter_upwards [this] with i hi; simpa [dist_eq_norm] using hi
  have hev2 : ∀ᶠ i in l, ‖(∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) -
      (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))‖ < ε / 6 := by
    have := Metric.tendsto_nhds.mp hfin_lim (ε / 6) (by linarith)
    filter_upwards [this] with i hi; simpa [dist_eq_norm] using hi
  obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
  rw [dist_eq_norm]
  have hdecomp : (∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) - L =
      ((∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))) +
      ((∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ))) +
      ((∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) - F i) +
      (F i - L) := by ring
  rw [hdecomp]
  have hi2' : ‖(∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) -
      (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ))‖ < ε / 6 := by
    rwa [norm_sub_rev]
  have hFt' : ‖(∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) - F i‖ ≤ 2 * B * (1 / ((M + 1 : ℕ) : ℝ)) := by
    rw [norm_sub_rev]; exact hF_tail i
  calc ‖_ + _ + _ + _‖
      ≤ ‖((∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))) +
          ((∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ))) +
          ((∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) - F i)‖ + ‖F i - L‖ := norm_add_le _ _
    _ ≤ (‖((∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))) +
          ((∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)))‖ +
          ‖(∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) - F i‖) + ‖F i - L‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ((‖(∑ k ∈ Finset.Icc 1 N, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ))‖ +
          ‖(∑ k ∈ Finset.Icc 1 M, c k / (k : ℂ)) - (∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ))‖) +
          ‖(∑ k ∈ Finset.Icc 1 M, c k * (W i k : ℂ)) - F i‖) + ‖F i - L‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε := by linarith

private lemma tendsto_log_series_unit {z : ℂ} (hzn : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, z ^ k / (k : ℂ)) atTop (𝓝 (-Complex.log (1 - z))) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hB : 0 ≤ 2 / ‖1 - z‖ := by positivity
  have hA : ∀ N : ℕ, ‖∑ k ∈ Finset.Icc 1 N, z ^ k‖ ≤ 2 / ‖1 - z‖ := by
    intro N
    have hgeom : (∑ k ∈ Finset.Icc 1 N, z ^ k) * (1 - z) = z - z ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp; omega
        rw [hIcc, Finset.sum_insert (by simp), add_mul, ih]
        ring
    have hmul_norm : ‖∑ k ∈ Finset.Icc 1 N, z ^ k‖ * ‖1 - z‖ = ‖z - z ^ (N + 1)‖ := by
      rw [← norm_mul, hgeom]
    have hle : ‖z - z ^ (N + 1)‖ ≤ 2 := by
      calc ‖z - z ^ (N + 1)‖ ≤ ‖z‖ + ‖z ^ (N + 1)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hzn, one_pow]
        _ = 2 := by norm_num
    rw [le_div_iff₀ (norm_pos_iff.mpr h1z)]
    linarith
  let l := 𝓝[<] (1 : ℝ)
  let W : ℝ → ℕ → ℝ := fun r k => if k = 0 then 1 else max (min r 1) 0 ^ k / (k : ℝ)
  have hW0 : ∀ r k, 0 ≤ W r k := by
    intro r k; dsimp [W]; split_ifs <;> positivity
  have hW_anti : ∀ r, Antitone (W r) := by
    intro r a b hab
    dsimp [W]
    set t := max (min r 1) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have ht1 : t ≤ 1 := max_le (min_le_right _ _) (by norm_num)
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp
      · simp only [↓reduceIte, hb]
        have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (by omega)
        have htb : t ^ b ≤ 1 := pow_le_one₀ ht0 ht1
        exact (div_le_one (by positivity)).mpr (htb.trans hb1)
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      have hpow : t ^ b ≤ t ^ a := pow_le_pow_of_le_one ht0 ht1 hab
      have hden : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
      calc t ^ b / (b : ℝ) ≤ t ^ a / (b : ℝ) := div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ t ^ a / (a : ℝ) := div_le_div_of_nonneg_left (pow_nonneg ht0 a) (Nat.cast_pos.mpr (by omega)) hden
  have hW_le : ∀ r k, 1 ≤ k → W r k ≤ 1 / (k : ℝ) := by
    intro r k hk
    dsimp [W]
    rw [if_neg (by omega)]
    set t := max (min r 1) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have ht1 : t ≤ 1 := max_le (min_le_right _ _) (by norm_num)
    exact div_le_div_of_nonneg_right (pow_le_one₀ ht0 ht1) (by positivity)
  have hW_lim : ∀ k, 1 ≤ k → Tendsto (fun r : ℝ => W r k) l (𝓝 (1 / (k : ℝ))) := by
    intro k hk
    have hev : ∀ᶠ r in l, W r k = r ^ k / (k : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      dsimp [W]
      rw [if_neg (by omega), min_eq_left hr.2.le, max_eq_left hr.1.le]
    refine Tendsto.congr' (hev.mono fun r hr => hr.symm) ?_
    have h1 : Tendsto (fun r : ℝ => r ^ k / (k : ℝ)) l (𝓝 (1 ^ k / (k : ℝ))) :=
      (((continuous_pow k).tendsto 1).mono_left nhdsWithin_le_nhds).div_const _
    simpa using h1
  let F : ℝ → ℂ := fun r => -Complex.log (1 - ((max (min r 1) 0 : ℝ) : ℂ) * z)
  have hF_sum : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, z ^ k * (W r k : ℂ)) atTop (𝓝 (F r)) := by
    intro r hr
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hzn, mul_one]; exact hr.2
    have hhas := Complex.hasSum_taylorSeries_neg_log hnorm
    have hts := hhas.tendsto_sum_nat
    have heq : ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N, z ^ k * (W r k : ℂ)) =
        ∑ k ∈ Finset.range (N + 1), ((r : ℂ) * z) ^ k / (k : ℂ) := by
      intro N
      rw [Finset.range_eq_Ico, show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, div_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp [W]
      rw [if_neg hk0, min_eq_left hr.2.le, max_eq_left hr.1.le]
      push_cast; rw [mul_pow]; ring
    have hFr : F r = -Complex.log (1 - (r : ℂ) * z) := by
      dsimp [F]; rw [min_eq_left hr.2.le, max_eq_left hr.1.le]
    rw [hFr]
    have hts' : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ((r : ℂ) * z) ^ k / (k : ℂ)) atTop
        (𝓝 (-Complex.log (1 - (r : ℂ) * z))) :=
      hts.comp (tendsto_add_atTop_nat 1)
    exact hts'.congr (fun N => (heq N).symm)
  let l' : Filter (Set.Ioo (0 : ℝ) 1) := Filter.comap Subtype.val l
  have hl'_nb : l'.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    have hmem : s ∩ Set.Ioo (0 : ℝ) 1 ∈ l :=
      Filter.inter_mem hs (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
    obtain ⟨r, hr1, hr2⟩ := Filter.nonempty_of_mem hmem
    exact ⟨⟨r, hr2⟩, hr1⟩
  have h1z_slit : 1 - z ∈ Complex.slitPlane := by
    left
    have hre_le : z.re ≤ 1 := by
      calc z.re ≤ |z.re| := le_abs_self _
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ = 1 := hzn
    have hre_ne : z.re ≠ 1 := by
      intro hre1
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_apply z
        have hnsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
        rw [hzn, one_pow] at hnsq
        nlinarith
      have him0 : z.im = 0 := by nlinarith
      exact hz1 (Complex.ext (by simp [hre1]) (by simp [him0]))
    have hre_lt : z.re < 1 := lt_of_le_of_ne hre_le hre_ne
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hF_lim : Tendsto (fun r : Set.Ioo (0 : ℝ) 1 => F r.val) l' (𝓝 (-Complex.log (1 - z))) := by
    have hcont : ContinuousAt (fun w : ℂ => -Complex.log (1 - w)) z := by
      have hlog : ContinuousAt Complex.log (1 - z) := (Complex.hasDerivAt_log h1z_slit).continuousAt
      exact (hlog.comp (continuousAt_const.sub continuousAt_id)).neg
    have hrz : Tendsto (fun r : Set.Ioo (0 : ℝ) 1 => ((max (min r.val 1) 0 : ℝ) : ℂ) * z) l' (𝓝 z) := by
      have hv : Tendsto (fun r : Set.Ioo (0 : ℝ) 1 => r.val) l' (𝓝 1) :=
        (tendsto_comap (f := Subtype.val)).mono_right nhdsWithin_le_nhds
      have heq : ∀ r : Set.Ioo (0 : ℝ) 1, ((max (min r.val 1) 0 : ℝ) : ℂ) * z = (r.val : ℂ) * z := by
        intro r; rw [min_eq_left r.2.2.le, max_eq_left r.2.1.le]
      simp_rw [heq]
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hv).mul_const z
    exact hcont.tendsto.comp hrz
  exact @tendsto_of_uniform_tail _ _ hB hA _ l' hl'_nb
    (fun r k => W r.val k) (fun r => F r.val) (-Complex.log (1 - z))
    (fun r k => hW0 r.val k)
    (fun r => hW_anti r.val)
    (fun r k hk => hW_le r.val k hk)
    (fun k hk => (hW_lim k hk).comp (tendsto_comap (f := Subtype.val)))
    (fun r => hF_sum r.val r.2)
    hF_lim

private lemma char_norm_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (x : ZMod m) :
    ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · rcases hu with ⟨u, rfl⟩
    have hpow : u ^ Fintype.card (ZMod m)ˣ = 1 := pow_card_eq_one
    have h1 : ‖χ u‖ ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one, norm_one]
    have hpos : 0 < Fintype.card (ZMod m)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ u‖ ^ Fintype.card (ZMod m)ˣ := one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num

private lemma tendsto_char_series_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k / (k : ℂ)) atTop (𝓝 (LFunction χ 1)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hsum_per : ∑ a : ZMod m, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have hB : 0 ≤ (m : ℝ) := by positivity
  have hA : ∀ N : ℕ, ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (m : ℝ) := by
    intro N
    have hstep : ∀ q r : ℕ, r < m →
        ∑ k ∈ Finset.Icc 1 (q * m + r), χ k = ∑ k ∈ Finset.Icc 1 r, χ k := by
      intro q r hr
      induction q with
      | zero => simp
      | succ q ih =>
        have hqm : (q + 1) * m = q * m + m := by ring
        have hU : Finset.Icc 1 ((q + 1) * m + r) =
            Finset.Icc 1 (q * m + r) ∪ Finset.Icc (q * m + r + 1) ((q + 1) * m + r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hD : Disjoint (Finset.Icc 1 (q * m + r)) (Finset.Icc (q * m + r + 1) ((q + 1) * m + r)) := by
          rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Icc] at hx hy; omega
        rw [hU, Finset.sum_union hD, ih]
        have hblock : ∑ k ∈ Finset.Icc (q * m + r + 1) ((q + 1) * m + r), χ k = 0 := by
          have hbij : ∑ k ∈ Finset.Icc (q * m + r + 1) ((q + 1) * m + r), χ k =
              ∑ a : ZMod m, χ a := by
            refine Finset.sum_bij (fun k _ => (k : ZMod m)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro a ha b hb hab
              simp only [Finset.mem_Icc] at ha hb
              have hmod := (ZMod.natCast_eq_natCast_iff' a b m).mp hab
              have hdiff : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)] := by
                rw [Int.ModEq]; exact_mod_cast hmod
              obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hdiff.symm
              have ht0 : t = 0 := by nlinarith
              rw [ht0, mul_zero] at ht
              omega
            · intro a _
              let offset := (a - ((q * m + r + 1 : ℕ) : ZMod m)).val
              have hoff : offset < m := ZMod.val_lt _
              refine ⟨q * m + r + 1 + offset, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
              simp [offset]
          rw [hbij, hsum_per]
        rw [hblock, add_zero]
    have hdiv := Nat.div_add_mod N m
    have hmod : N % m < m := Nat.mod_lt N hm0
    have heq : ∑ k ∈ Finset.Icc 1 N, χ k = ∑ k ∈ Finset.Icc 1 (N % m), χ k := by
      have := hstep (N / m) (N % m) hmod
      rwa [mul_comm (N / m) m, hdiv] at this
    rw [heq]
    calc ‖∑ k ∈ Finset.Icc 1 (N % m), χ k‖
        ≤ ∑ k ∈ Finset.Icc 1 (N % m), ‖χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 (N % m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => char_norm_le_one χ _
      _ = ((Finset.Icc 1 (N % m)).card : ℝ) := by simp
      _ ≤ (m : ℝ) := by
          have : (Finset.Icc 1 (N % m)).card = N % m := by simp
          rw [this]; exact_mod_cast hmod.le
  let l := 𝓝[>] (1 : ℝ)
  let l' : Filter (Set.Ioi (1 : ℝ)) := Filter.comap Subtype.val l
  have hl'_nb : l'.NeBot := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    have hmem : s ∩ Set.Ioi (1 : ℝ) ∈ l := Filter.inter_mem hs self_mem_nhdsWithin
    obtain ⟨σ, hσ1, hσ2⟩ := Filter.nonempty_of_mem hmem
    exact ⟨⟨σ, hσ2⟩, hσ1⟩
  let W : Set.Ioi (1 : ℝ) → ℕ → ℝ := fun σ k => if k = 0 then 1 else (k : ℝ) ^ (-σ.val)
  have hW0 : ∀ σ k, 0 ≤ W σ k := by
    intro σ k; dsimp [W]; split_ifs
    · norm_num
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hW_anti : ∀ σ, Antitone (W σ) := by
    intro σ a b hab
    dsimp [W]
    have hσ1 : (1 : ℝ) < σ.val := σ.2
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; simp
      · simp only [↓reduceIte, hb]
        have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr (by omega)
        calc (b : ℝ) ^ (-σ.val) ≤ (1 : ℝ) ^ (-σ.val) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one hb1 (by linarith)
          _ = 1 := Real.one_rpow _
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr hab) (by linarith)
  have hW_le : ∀ σ k, 1 ≤ k → W σ k ≤ 1 / (k : ℝ) := by
    intro σ k hk
    dsimp [W]; rw [if_neg (by omega)]
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hσ1 : (1 : ℝ) < σ.val := σ.2
    have h1 : (k : ℝ) ^ (-σ.val) ≤ (k : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    simpa [Real.rpow_neg_one, one_div] using h1
  have hW_lim : ∀ k, 1 ≤ k → Tendsto (fun σ : Set.Ioi (1 : ℝ) => W σ k) l' (𝓝 (1 / (k : ℝ))) := by
    intro k hk
    have hv : Tendsto (fun σ : Set.Ioi (1 : ℝ) => σ.val) l' (𝓝 1) :=
      (tendsto_comap (f := Subtype.val)).mono_right nhdsWithin_le_nhds
    have heq : ∀ σ : Set.Ioi (1 : ℝ), W σ k = (k : ℝ) ^ (-σ.val) := by
      intro σ; dsimp [W]; rw [if_neg (by omega)]
    simp_rw [heq]
    have hcont : ContinuousAt (fun x : ℝ => (k : ℝ) ^ (-x)) 1 :=
      (continuousAt_const.rpow continuousAt_id.neg (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
    have hlim : Tendsto (fun σ : Set.Ioi (1 : ℝ) => (k : ℝ) ^ (-σ.val)) l' (𝓝 ((k : ℝ) ^ (-(1 : ℝ)))) :=
      hcont.tendsto.comp hv
    simpa [Real.rpow_neg_one, one_div] using hlim
  have hF_sum : ∀ σ : Set.Ioi (1 : ℝ),
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k * (W σ k : ℂ)) atTop (𝓝 (LFunction χ (σ.val : ℂ))) := by
    intro σ
    have hre : 1 < ((σ.val : ℂ)).re := by rw [Complex.ofReal_re]; exact σ.2
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    have hsum : LSeriesSummable (fun n => χ n) (σ.val : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => char_norm_le_one χ n) hre
    have hts := hsum.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N, χ k * (W σ k : ℂ)) =
        ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n => χ n) (σ.val : ℂ) k := by
      intro N
      rw [Finset.range_eq_Ico, show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
      simp only [LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp [W]
      rw [if_neg hk0, LSeries.term_of_ne_zero hk0, div_eq_mul_inv]
      congr 1
      rw [← Complex.cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg k)]
      simp
    have hts' := hts.comp (tendsto_add_atTop_nat 1)
    exact hts'.congr (fun N => (heq N).symm)
  have hF_lim : Tendsto (fun σ : Set.Ioi (1 : ℝ) => LFunction χ (σ.val : ℂ)) l' (𝓝 (LFunction χ 1)) := by
    have hv : Tendsto (fun σ : Set.Ioi (1 : ℝ) => (σ.val : ℂ)) l' (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun σ : Set.Ioi (1 : ℝ) => σ.val) l' (𝓝 (1 : ℝ)) :=
        (tendsto_comap (f := Subtype.val)).mono_right nhdsWithin_le_nhds
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    exact (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt.tendsto.comp hv
  exact @tendsto_of_uniform_tail _ _ hB hA _ l' hl'_nb W (fun σ => LFunction χ (σ.val : ℂ))
    (LFunction χ 1) hW0 hW_anti hW_le hW_lim hF_sum hF_lim

private noncomputable def stdAddChar (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ where
  toFun a := Complex.exp (2 * Real.pi * I * (a.val : ℂ) / m)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← Complex.exp_add]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hval : ((a + b).val : ℕ) = (a.val + b.val) % m := ZMod.val_add a b
    have hdiv := Nat.div_add_mod (a.val + b.val) m
    have hcast : ((a.val : ℂ) + (b.val : ℂ)) = ((a + b).val : ℂ) + (m : ℂ) * (((a.val + b.val) / m : ℕ) : ℂ) := by
      rw [hval]
      have h := congrArg (Nat.cast : ℕ → ℂ) hdiv.symm
      push_cast at h
      linear_combination h
    have harg : 2 * Real.pi * I * (a.val : ℂ) / m + 2 * Real.pi * I * (b.val : ℂ) / m =
        2 * Real.pi * I * ((a + b).val : ℂ) / m + ((((a.val + b.val) / m : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      have h1 : 2 * Real.pi * I * (a.val : ℂ) / m + 2 * Real.pi * I * (b.val : ℂ) / m =
          2 * Real.pi * I * ((a.val : ℂ) + (b.val : ℂ)) / m := by ring
      rw [h1, hcast]
      simp only [Int.cast_natCast]
      field_simp [hm0]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdAddChar_apply {m : ℕ} [NeZero m] (a : ZMod m) :
    stdAddChar m a = Complex.exp (2 * Real.pi * I * (a.val : ℂ) / m) := rfl

private lemma stdAddChar_apply_ne_one {m : ℕ} [NeZero m] {a : ZMod m} (ha : a ≠ 0) :
    stdAddChar m a ≠ 1 := by
  intro h1
  rw [stdAddChar_apply, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpiI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (a.val : ℂ) = (k : ℂ) * m := by
    have : 2 * Real.pi * I * ((a.val : ℂ) / m) = 2 * Real.pi * I * (k : ℂ) := by
      calc 2 * Real.pi * I * ((a.val : ℂ) / m) = 2 * Real.pi * I * (a.val : ℂ) / m := by ring
        _ = k * (2 * Real.pi * I) := hk
        _ = 2 * Real.pi * I * k := by ring
    have h3 := mul_left_cancel₀ hpiI this
    exact (div_eq_iff hm0).mp h3
  have hint : (a.val : ℤ) = k * (m : ℤ) := by exact_mod_cast h2
  have hlt : a.val < m := a.val_lt
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hint
  omega

private lemma stdAddChar_norm {m : ℕ} [NeZero m] (a : ZMod m) : ‖stdAddChar m a‖ = 1 := by
  rw [stdAddChar_apply]
  have harg : (2 * Real.pi * I * (a.val : ℂ) / m) = (((2 * Real.pi * a.val / m : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma stdAddChar_neg {m : ℕ} [NeZero m] (a : ZMod m) :
    stdAddChar m (-a) = star (stdAddChar m a) := by
  have hmul : stdAddChar m (-a) * stdAddChar m a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hstar : star (stdAddChar m a) * stdAddChar m a = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, stdAddChar_norm]; simp
  have hne : stdAddChar m a ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma norm_one_sub_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    ‖1 - stdAddChar m a‖ = |2 * Real.sin (Real.pi * (a.val : ℝ) / m)| := by
  rw [stdAddChar_apply]
  set θ : ℝ := Real.pi * (a.val : ℝ) / m
  have harg : 2 * Real.pi * I * (a.val : ℂ) / m = ((2 * θ : ℝ) : ℂ) * I := by
    dsimp [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hsq : ‖1 - (Complex.cos (2 * θ : ℝ) + Complex.sin (2 * θ : ℝ) * I)‖ ^ 2 =
      |2 * Real.sin θ| ^ 2 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, Complex.sub_im,
      Complex.one_im, Complex.add_im, Complex.mul_im, mul_one, zero_add, zero_sub]
    rw [sq_abs]
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have := Real.cos_two_mul θ
      have hs := Real.sin_sq_add_cos_sq θ
      linarith
    have hs2 := Real.sin_sq_add_cos_sq (2 * θ)
    nlinarith [hc2, hs2]
  have h1 : 0 ≤ ‖1 - (Complex.cos (2 * θ : ℝ) + Complex.sin (2 * θ : ℝ) * I)‖ := norm_nonneg _
  have h2 : 0 ≤ |2 * Real.sin θ| := abs_nonneg _
  nlinarith

private lemma gaussSum_stdAddChar_ne_zero {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) : gaussSum χ (stdAddChar m) ≠ 0 := by
  intro hz
  have hzero : ∀ a : ZMod m, gaussSum χ ((stdAddChar m).mulShift a) = 0 := by
    intro a
    rw [gaussSum_mulShift_of_isPrimitive _ hχ a, hz, mul_zero]
  have hsum0 : ∑ a : ZMod m, gaussSum χ ((stdAddChar m).mulShift a) * star (stdAddChar m a) = 0 := by
    simp [hzero]
  have hsum1 : ∑ a : ZMod m, gaussSum χ ((stdAddChar m).mulShift a) * star (stdAddChar m a) =
      (m : ℂ) * χ 1 := by
    simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod m, ∑ a : ZMod m, χ x * stdAddChar m (a * x) * star (stdAddChar m a) =
        if x = 1 then (m : ℂ) * χ 1 else 0 := by
      intro x
      have hfactor : ∀ a : ZMod m, χ x * stdAddChar m (a * x) * star (stdAddChar m a) =
          χ x * stdAddChar m (a * (x - 1)) := by
        intro a
        rw [mul_assoc, ← stdAddChar_neg, ← AddChar.map_add_eq_mul]
        congr 2; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      by_cases hx1 : x = 1
      · subst hx1; simp [ZMod.card]
      · rw [if_neg hx1]
        have hne1 : stdAddChar m (x - 1) ≠ 1 := stdAddChar_apply_ne_one (sub_ne_zero.mpr hx1)
        have hvan : ∑ a : ZMod m, stdAddChar m (a * (x - 1)) = 0 := by
          have hmul_eq : stdAddChar m (x - 1) * ∑ a : ZMod m, stdAddChar m (a * (x - 1)) =
              ∑ a : ZMod m, stdAddChar m (a * (x - 1)) := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun a => ?_
            simp only [Equiv.coe_addRight, ← AddChar.map_add_eq_mul]
            congr 1; ring
          have : (stdAddChar m (x - 1) - 1) * ∑ a : ZMod m, stdAddChar m (a * (x - 1)) = 0 := by
            linear_combination hmul_eq
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
        rw [hvan, mul_zero]
    simp_rw [hinner]
    simp
  rw [hsum0, map_one, mul_one] at hsum1
  exact (Nat.cast_ne_zero.mpr (NeZero.ne m)) hsum1.symm

private lemma LFunction_mul_gaussSum_eq_sum_log {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    LFunction χ⁻¹ 1 * gaussSum χ (stdAddChar m) =
      ∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val)) := by
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
    have : m = 1 := hχ.symm.trans hc
    omega
  have hχinv_ne1 : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ_ne1
  have hpartial : ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 N, χ⁻¹ k / (k : ℂ)) * gaussSum χ (stdAddChar m) =
      ∑ a : (ZMod m)ˣ, χ a.val * (∑ k ∈ Finset.Icc 1 N, (stdAddChar m a.val) ^ k / (k : ℂ)) := by
    intro N
    rw [Finset.sum_mul]
    have hstep : ∀ k ∈ Finset.Icc 1 N,
        χ⁻¹ (k : ZMod m) / (k : ℂ) * gaussSum χ (stdAddChar m) =
        ∑ a : (ZMod m)ˣ, χ a.val * ((stdAddChar m a.val) ^ k / (k : ℂ)) := by
      intro k _
      have hg := gaussSum_mulShift_of_isPrimitive (stdAddChar m) hχ (k : ZMod m)
      have hpow : ∀ a : ZMod m, (stdAddChar m).mulShift (k : ZMod m) a = (stdAddChar m a) ^ k := by
        intro a
        simp only [AddChar.mulShift_apply, mul_comm (k : ZMod m) a]
        have : a * (k : ZMod m) = k • a := by simp [nsmul_eq_mul, mul_comm]
        rw [this, AddChar.map_nsmul_eq_pow]
      have hg' : χ⁻¹ (k : ZMod m) * gaussSum χ (stdAddChar m) =
          ∑ a : (ZMod m)ˣ, χ a.val * (stdAddChar m a.val) ^ k := by
        rw [← hg, gaussSum]
        simp_rw [hpow]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Units.val : (ZMod m)ˣ → ZMod m)))]
        · rw [Finset.sum_image (fun x _ y _ h => Units.ext h)]
        · intro x _ hx
          have hnu : ¬ IsUnit x := by
            intro hu
            exact hx (Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩)
          rw [MulChar.map_nonunit χ hnu, zero_mul]
      calc χ⁻¹ (k : ZMod m) / (k : ℂ) * gaussSum χ (stdAddChar m)
          = (χ⁻¹ (k : ZMod m) * gaussSum χ (stdAddChar m)) / (k : ℂ) := by ring
        _ = (∑ a : (ZMod m)ˣ, χ a.val * (stdAddChar m a.val) ^ k) / (k : ℂ) := by rw [hg']
        _ = ∑ a : (ZMod m)ˣ, χ a.val * ((stdAddChar m a.val) ^ k / (k : ℂ)) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have htLHS : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ⁻¹ k / (k : ℂ)) * gaussSum χ (stdAddChar m))
      atTop (𝓝 (LFunction χ⁻¹ 1 * gaussSum χ (stdAddChar m))) :=
    (tendsto_char_series_one χ⁻¹ hχinv_ne1).mul_const _
  have htRHS : Tendsto (fun N : ℕ => ∑ a : (ZMod m)ˣ, χ a.val * (∑ k ∈ Finset.Icc 1 N, (stdAddChar m a.val) ^ k / (k : ℂ)))
      atTop (𝓝 (∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val)))) :=
    tendsto_finsetSum
      (f := fun (a : (ZMod m)ˣ) (N : ℕ) => χ a.val * (∑ k ∈ Finset.Icc 1 N, (stdAddChar m a.val) ^ k / (k : ℂ)))
      Finset.univ fun a _ => by
      have ha0 : a.val ≠ 0 := by
        intro h0
        have h10 : (1 : ZMod m) = 0 := by
          calc (1 : ZMod m) = a.val * (a⁻¹).val := by simp
            _ = 0 := by rw [h0, zero_mul]
        have : m = 1 := (ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm))
        omega
      exact (tendsto_log_series_unit (stdAddChar_norm a.val) (stdAddChar_apply_ne_one ha0)).const_mul (χ a.val)
  exact tendsto_nhds_unique htLHS (htRHS.congr (fun N => (hpartial N).symm))

private lemma two_mul_sum_log_one_sub_eq_sum_log_sin {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (heven : χ (-1) = 1) :
    2 * (∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val))) =
      -2 * (∑ a : (ZMod m)ˣ, χ a.val * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
  have hneg_sum : ∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val)) =
      ∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m (-a.val))) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod m)ˣ)) _ _ fun a => ?_
    simp only [Equiv.coe_mulLeft, Units.val_neg, neg_one_mul, neg_neg]
    have hχneg : χ (-a.val) = χ a.val := by
      rw [show -a.val = (-1 : ZMod m) * a.val by ring, map_mul, heven, one_mul]
    rw [hχneg]
  calc 2 * (∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val)))
      = (∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val))) +
        (∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m (-a.val)))) := by
          rw [two_mul]; congr 1
    _ = ∑ a : (ZMod m)ˣ, χ a.val * (-(Complex.log (1 - stdAddChar m a.val) + Complex.log (1 - stdAddChar m (-a.val)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : (ZMod m)ˣ, χ a.val * (-2 * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          have ha0 : a.val ≠ 0 := by
            intro h0
            have h10 : (1 : ZMod m) = 0 := by
              calc (1 : ZMod m) = a.val * (a⁻¹).val := by simp
                _ = 0 := by rw [h0, zero_mul]
            exact (by omega : m ≠ 1) (ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm))
          have h1e_re : 0 < (1 - stdAddChar m a.val).re := by
            have hle : (stdAddChar m a.val).re ≤ 1 :=
              (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (stdAddChar_norm a.val).le)
            have hne : (stdAddChar m a.val).re ≠ 1 := by
              intro hr1
              have hsq : (stdAddChar m a.val).re ^ 2 + (stdAddChar m a.val).im ^ 2 = 1 := by
                have hnsq := Complex.normSq_eq_norm_sq (stdAddChar m a.val)
                rw [stdAddChar_norm a.val, one_pow, Complex.normSq_apply] at hnsq
                nlinarith
              have him0 : (stdAddChar m a.val).im = 0 := by nlinarith
              exact stdAddChar_apply_ne_one ha0 (Complex.ext (by simp [hr1]) (by simp [him0]))
            have hlt : (stdAddChar m a.val).re < 1 := lt_of_le_of_ne hle hne
            simp only [Complex.sub_re, Complex.one_re]; linarith
          have hconj : 1 - stdAddChar m (-a.val) = star (1 - stdAddChar m a.val) := by
            rw [stdAddChar_neg]; simp
          rw [hconj, Complex.star_def, Complex.log_conj (1 - stdAddChar m a.val)
            (fun him => by linarith [(Complex.arg_eq_pi_iff.mp him).1]), ← Complex.star_def]
          have hadd : Complex.log (1 - stdAddChar m a.val) + star (Complex.log (1 - stdAddChar m a.val)) =
              2 * ((Complex.log (1 - stdAddChar m a.val)).re : ℂ) := by
            apply Complex.ext <;> simp <;> ring
          rw [hadd, Complex.log_re, norm_one_sub_stdAddChar]
          ring
    _ = -2 * (∑ a : (ZMod m)ˣ, χ a.val * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring

private lemma log_sin_char_sum_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (heven : χ (-1) = 1) :
    (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) ≠ 0 := by
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
    have : m = 1 := hχ.symm.trans hc
    omega
  have hL_ne0 : LFunction χ⁻¹ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero (inv_ne_one.mpr hχ_ne1)
  have hτ_ne0 : gaussSum χ (stdAddChar m) ≠ 0 := gaussSum_stdAddChar_ne_zero hχ
  have hlim_eq := LFunction_mul_gaussSum_eq_sum_log hm hχ
  have hpair := two_mul_sum_log_one_sub_eq_sum_log_sin hm heven
  intro hT0
  rw [hT0, mul_zero] at hpair
  have h0 : ∑ a : (ZMod m)ˣ, χ a.val * (-Complex.log (1 - stdAddChar m a.val)) = 0 :=
    (mul_eq_zero.mp hpair).resolve_left (by norm_num)
  rw [h0] at hlim_eq
  exact mul_ne_zero hL_ne0 hτ_ne0 hlim_eq

/-! ### Part 3: Primitive character projection onto top conductor -/

private lemma abs_cos_periodic_nat (n : ℕ) (a b : ℕ) (hmod : a % n = b % n) :
    |2 * Real.cos ((a : ℝ) * Real.pi / n)| = |2 * Real.cos ((b : ℝ) * Real.pi / n)| := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hab : ∃ k : ℤ, (a : ℤ) = (b : ℤ) + k * (n : ℤ) := by
    have : (a : ℤ) % (n : ℤ) = (b : ℤ) % (n : ℤ) := by exact_mod_cast hmod
    exact ⟨(a : ℤ) / n - (b : ℤ) / n, by linarith [Int.mul_ediv_add_emod (a : ℤ) n, Int.mul_ediv_add_emod (b : ℤ) n]⟩
  rcases hab with ⟨k, hk⟩
  have harg : (a : ℝ) * Real.pi / n = (b : ℝ) * Real.pi / n + (k : ℝ) * Real.pi := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hkR : (a : ℝ) = (b : ℝ) + (k : ℝ) * (n : ℝ) := by exact_mod_cast hk
    rw [hkR]; field_simp [hnR]
  rw [harg, Real.cos_add_int_mul_pi]
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_cos_two_mul_odd {m a : ℕ} (hodd : _root_.Odd m) (ha : _root_.Odd a) :
    |2 * Real.cos ((a : ℝ) * Real.pi / (2 * m : ℕ))| =
      |2 * Real.sin ((((m + 1) / 2 * a : ℕ) : ℝ) * Real.pi / m)| := by
  have hm0 : (m : ℝ) ≠ 0 := by rcases hodd with ⟨t, rfl⟩; positivity
  rcases hodd with ⟨t, rfl⟩
  rcases ha with ⟨s, rfl⟩
  have hhalf : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  rw [hhalf]
  have h1 : ((2 * s + 1 : ℕ) : ℝ) * Real.pi / ((2 * (2 * t + 1) : ℕ) : ℝ) =
      Real.pi / 2 - (((t - s : ℤ) : ℝ) * Real.pi / ((2 * t + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hm0]; ring
  rw [h1, Real.cos_pi_div_two_sub]
  -- Now compare sin((t - s)π/m) and sin(((t+1)*(2s+1))π/m): their sum or diff is integer * π!
  have h2 : (((t + 1) * (2 * s + 1) : ℕ) : ℝ) * Real.pi / ((2 * t + 1 : ℕ) : ℝ) =
      -(((t - s : ℤ) : ℝ) * Real.pi / ((2 * t + 1 : ℕ) : ℝ)) + ((s + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast; field_simp [hm0]; ring
  rw [h2, Real.sin_add_int_mul_pi, Real.sin_neg]
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_sin_periodic_nat (m a b : ℕ) (hmod : a % m = b % m) :
    |2 * Real.sin ((a : ℝ) * Real.pi / m)| = |2 * Real.sin ((b : ℝ) * Real.pi / m)| := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hab : ∃ k : ℤ, (a : ℤ) = (b : ℤ) + k * (m : ℤ) := by
    have : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := by exact_mod_cast hmod
    exact ⟨(a : ℤ) / m - (b : ℤ) / m, by linarith [Int.mul_ediv_add_emod (a : ℤ) m, Int.mul_ediv_add_emod (b : ℤ) m]⟩
  rcases hab with ⟨k, hk⟩
  have harg : (a : ℝ) * Real.pi / m = (b : ℝ) * Real.pi / m + (k : ℝ) * Real.pi := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hkR : (a : ℝ) = (b : ℝ) + (k : ℝ) * (m : ℝ) := by exact_mod_cast hk
    rw [hkR]; field_simp [hmR]
  rw [harg, Real.sin_add_int_mul_pi]
  simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma level_dvd_two_mul (n : ℕ) : level n ∣ 2 * n := by
  unfold level
  split_ifs with h
  · exact ⟨4, by omega⟩
  · exact ⟨2, by omega⟩

private lemma log_cos_depends_on_level {L n : ℕ} [NeZero L] (h2L : 2 ∣ L) (_hn4 : 4 ≤ n) (h2nL : 2 * n ∣ L)
    (a b : (ZMod L)ˣ)
    (hlev : ZMod.unitsMap (dvd_trans (level_dvd_two_mul n) h2nL) a =
            ZMod.unitsMap (dvd_trans (level_dvd_two_mul n) h2nL) b) :
    Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| =
    Real.log |2 * Real.cos ((b.val.val : ℝ) * Real.pi / n)| := by
  have hlev_dvd : level n ∣ L := dvd_trans (level_dvd_two_mul n) h2nL
  have hcast_eq : (a.val.val : ZMod (level n)) = (b.val.val : ZMod (level n)) := by
    have h1 := congrArg Units.val hlev
    simpa [ZMod.unitsMap_val, ZMod.cast_natCast hlev_dvd] using h1
  have hmod : a.val.val % level n = b.val.val % level n :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast_eq
  congr 1
  by_cases h42 : n % 4 = 2
  · have hlev_eq : level n = n / 2 := by simp [level, h42]
    have hodd_k : _root_.Odd (n / 2) := ⟨n / 4, by omega⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    have hodd_a : _root_.Odd a.val.val := by
      have hc := (ZMod.isUnit_iff_coprime a.val.val L).mp (by simp)
      exact Nat.coprime_two_right.mp (hc.coprime_dvd_right h2L)
    have hodd_b : _root_.Odd b.val.val := by
      have hc := (ZMod.isUnit_iff_coprime b.val.val L).mp (by simp)
      exact Nat.coprime_two_right.mp (hc.coprime_dvd_right h2L)
    rw [hn_eq, abs_cos_two_mul_odd hodd_k hodd_a, abs_cos_two_mul_odd hodd_k hodd_b]
    apply abs_sin_periodic_nat
    rw [hlev_eq] at hmod
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  · have hlev_eq : level n = n := by simp [level, h42]
    rw [hlev_eq] at hmod
    exact abs_cos_periodic_nat n a.val.val b.val.val hmod

private lemma exists_unit_lift_ker {L m k : ℕ} [NeZero L] [NeZero m] [NeZero k]
    (hmL : m ∣ L) (hkL : k ∣ L) (hkm : k < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ∃ u : (ZMod L)ˣ, ZMod.unitsMap hkL u = 1 ∧ χ (ZMod.unitsMap hmL u) ≠ 1 := by
  let g := m.gcd k
  have hgm : g ∣ m := Nat.gcd_dvd_left m k
  have hgk : g ∣ k := Nat.gcd_dvd_right m k
  have hglt : g < m := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hgk) hkm
  have hnotfac : ¬ χ.FactorsThrough g := by
    intro hfac
    have hle : χ.conductor ≤ g := Nat.sInf_le hfac
    rw [hχ] at hle
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hgm] at hnotfac
  rw [SetLike.le_def] at hnotfac
  push Not at hnotfac
  obtain ⟨v, hvker, hvne⟩ := hnotfac
  have hv1 : ZMod.unitsMap hgm v = 1 := hvker
  have hχv : χ v ≠ 1 := fun h => hvne (Units.ext (by simpa using h))
  -- Lift (v mod m, 1 mod k) to ZMod (m.lcm k) using Bezout
  have hvm_mod : (v.val.val : ℤ) ≡ 1 [ZMOD (g : ℤ)] := by
    have h1 : (v.val.val : ZMod g) = (1 : ZMod g) := by
      have := congrArg Units.val hv1
      simpa [ZMod.unitsMap_val, ZMod.cast_natCast hgm] using this
    rw [show (1 : ZMod g) = ((1 : ℤ) : ZMod g) by simp,
        show (v.val.val : ZMod g) = ((v.val.val : ℤ) : ZMod g) by simp] at h1
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h1
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ (v.val.val : ℤ) - 1 := Int.modEq_iff_dvd.mp hvm_mod.symm
  have hbez := Int.gcd_eq_gcd_ab (m : ℤ) (k : ℤ)
  have hg_eq : (g : ℤ) = Int.gcd (m : ℤ) (k : ℤ) := by simp [g]
  rw [← hg_eq] at hbez
  let w : ℤ := (v.val.val : ℤ) - (m : ℤ) * Int.gcdA (m : ℤ) (k : ℤ) * t
  have hwm : (w : ZMod m) = v.val := by
    have : (w : ZMod m) = (v.val.val : ZMod m) := by
      dsimp [w]; push_cast; simp
    simpa using this
  have hwk : (w : ZMod k) = 1 := by
    have h1 : w = 1 + (k : ℤ) * (Int.gcdB (m : ℤ) (k : ℤ) * t) := by
      dsimp [w]; linear_combination ht + t * hbez
    rw [h1]; push_cast; simp
  let M := m.lcm k
  have hML : M ∣ L := Nat.lcm_dvd hmL hkL
  have hmM : m ∣ M := Nat.dvd_lcm_left m k
  have hkM : k ∣ M := Nat.dvd_lcm_right m k
  have hMpos : 0 < M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne m) (NeZero.ne k))
  have : NeZero M := ⟨hMpos.ne'⟩
  -- Show (w : ZMod M) is a unit because gcd(w, m) = 1 and gcd(w, k) = 1
  have hunit_w : IsUnit (w : ZMod M) := by
    have hcop_of_unit : ∀ {d : ℕ} [NeZero d], IsUnit (w : ZMod d) → IsCoprime w (d : ℤ) := by
      intro d _ hu
      rcases hu with ⟨u, hu⟩
      have h1 : (((((u⁻¹ : ZMod d).val : ℤ) * w : ℤ) : ZMod d)) = ((1 : ℤ) : ZMod d) := by
        push_cast; rw [ZMod.natCast_zmod_val, ← hu]; simp
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
      exact ⟨((u⁻¹ : ZMod d).val : ℤ), q, by linear_combination -hq⟩
    have hcop_m : IsCoprime w (m : ℤ) := hcop_of_unit (by rw [hwm]; exact v.isUnit)
    have hcop_k : IsCoprime w (k : ℤ) := hcop_of_unit (by rw [hwk]; exact isUnit_one)
    have hcop_mk : IsCoprime w ((m : ℤ) * (k : ℤ)) := hcop_m.mul_right hcop_k
    have hM_dvd_mk : (M : ℤ) ∣ (m : ℤ) * (k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.lcm_dvd_mul m k)
    have hcop_M : IsCoprime w (M : ℤ) := IsCoprime.of_isCoprime_of_dvd_right hcop_mk hM_dvd_mk
    rcases hcop_M with ⟨a, b, hab⟩
    exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod M), by
      have hcast := congrArg (Int.cast : ℤ → ZMod M) hab
      simpa [mul_comm] using hcast⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hML hunit_w.unit
  refine ⟨u, ?_, ?_⟩
  · apply Units.ext
    have hcomp : ZMod.unitsMap hkL u = ZMod.unitsMap hkM (ZMod.unitsMap hML u) := by
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    rw [hcomp, hu]
    simpa [ZMod.unitsMap_val, hunit_w.unit_spec, ZMod.cast_intCast hkM] using hwk
  · have hcomp : ZMod.unitsMap hmL u = ZMod.unitsMap hmM (ZMod.unitsMap hML u) := by
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    rw [hcomp, hu]
    have heq : ZMod.unitsMap hmM hunit_w.unit = v := by
      apply Units.ext
      simpa [ZMod.unitsMap_val, hunit_w.unit_spec, ZMod.cast_intCast hmM] using hwm
    rw [heq]; exact hχv

private lemma proj_eq_zero_of_level_lt {L m n : ℕ} [NeZero L] [NeZero m]
    (h2L : 2 ∣ L) (hmL : m ∣ L) (hn4 : 4 ≤ n) (h2nL : 2 * n ∣ L) (hlt : level n < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
      (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ) = 0 := by
  have hlev_pos : 0 < level n := by unfold level; split_ifs <;> omega
  have : NeZero (level n) := ⟨hlev_pos.ne'⟩
  have hlevL : level n ∣ L := dvd_trans (level_dvd_two_mul n) h2nL
  obtain ⟨u, huk, huχ⟩ := exists_unit_lift_ker hmL hlevL hlt hχ
  have hmul : χ (ZMod.unitsMap hmL u) *
      ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
        (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ) =
      ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
        (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun a => ?_
    simp only [Equiv.coe_mulLeft]
    have hlog : Real.log |2 * Real.cos (((u * a).val.val : ℝ) * Real.pi / n)| =
        Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| := by
      apply log_cos_depends_on_level h2L hn4 h2nL (u * a) a
      rw [map_mul, huk, one_mul]
    rw [hlog, map_mul, Units.val_mul, map_mul, mul_assoc]
  have : (χ (ZMod.unitsMap hmL u) - 1) *
      ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
        (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr huχ)

private lemma sum_unitsMap_fiber {L m : ℕ} [NeZero L] [NeZero m] (hmL : m ∣ L)
    (f : (ZMod m)ˣ → ℂ) :
    ∑ a : (ZMod L)ˣ, f (ZMod.unitsMap hmL a) =
      ((L.totient / m.totient : ℕ) : ℂ) * ∑ b : (ZMod m)ˣ, f b := by
  have hsurj : Function.Surjective (ZMod.unitsMap hmL) := ZMod.unitsMap_surjective hmL
  have hfib_card : ∀ b : (ZMod m)ˣ,
      (Finset.univ.filter (fun a : (ZMod L)ˣ => ZMod.unitsMap hmL a = b)).card =
      (Finset.univ.filter (fun a : (ZMod L)ˣ => ZMod.unitsMap hmL a = 1)).card := by
    intro b
    obtain ⟨a₀, rfl⟩ := hsurj b
    refine Finset.card_bij (fun a _ => a₀⁻¹ * a) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_mul, map_inv, ha, inv_mul_cancel]
    · intro a₁ _ a₂ _ h; exact mul_left_cancel h
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨a₀ * c, ?_, by simp⟩
      simp [map_mul, hc]
  have htot : (Finset.univ.filter (fun a : (ZMod L)ˣ => ZMod.unitsMap hmL a = 1)).card * m.totient =
      L.totient := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := ZMod.unitsMap hmL)
      (s := (Finset.univ : Finset (ZMod L)ˣ)) (t := (Finset.univ : Finset (ZMod m)ˣ))
      (fun _ _ => Finset.mem_univ _)
    simp_rw [hfib_card] at h1
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.card_univ,
        ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h1
    linarith
  have hm_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hk_eq : (Finset.univ.filter (fun a : (ZMod L)ˣ => ZMod.unitsMap hmL a = 1)).card =
      L.totient / m.totient := by
    rw [← htot, Nat.mul_div_cancel _ hm_pos]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.unitsMap hmL)
    (t := (Finset.univ : Finset (ZMod m)ˣ)) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcongr : ∑ a ∈ Finset.univ.filter (fun x : (ZMod L)ˣ => ZMod.unitsMap hmL x = b),
      f (ZMod.unitsMap hmL a) = ∑ _a ∈ Finset.univ.filter (fun x : (ZMod L)ˣ => ZMod.unitsMap hmL x = b), f b :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_card b, hk_eq]

private lemma totient_div_ne_zero {L m : ℕ} [NeZero L] [NeZero m] (hmL : m ∣ L) :
    ((L.totient / m.totient : ℕ) : ℂ) ≠ 0 := by
  have hm_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hle : m.totient ≤ L.totient := by
    have hsurj := ZMod.unitsMap_surjective hmL
    have hcard := Fintype.card_le_of_surjective _ hsurj
    rwa [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hcard
  exact Nat.cast_ne_zero.mpr (Nat.div_pos hle hm_pos).ne'

private lemma sin_pi_unit_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : (ZMod m)ˣ) :
    2 * Real.sin (Real.pi * (a.val.val : ℝ) / m) ≠ 0 := by
  intro h0
  have hs : Real.sin (Real.pi * (a.val.val : ℝ) / m) = 0 := by linarith
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (a.val.val : ℝ) = (k : ℝ) * m := by
    have : ((a.val.val : ℝ) / m) * Real.pi = (k : ℝ) * Real.pi := by
      rw [div_mul_eq_mul_div, mul_comm _ Real.pi, hk]
    have h2 := mul_right_cancel₀ hpi this
    field_simp [hmR] at h2
    linarith
  have hint : (a.val.val : ℤ) = k * (m : ℤ) := by exact_mod_cast hrat
  have hlt : a.val.val < m := a.val.val_lt
  have hne0 : a.val.val ≠ 0 := by
    intro h0
    have ha0 : (a : ZMod m) = 0 := (ZMod.val_eq_zero a.val).mp h0
    have h10 : (1 : ZMod m) = 0 := by
      calc (1 : ZMod m) = (a : ZMod m) * (a⁻¹ : ZMod m) := by simp
        _ = 0 := by rw [ha0, zero_mul]
    exact (by omega : m ≠ 1) (ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h10.symm))
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hint
  omega

private lemma log_cos_eq_log_sin_sub {m : ℕ} [NeZero m] (hm : 4 ≤ m) (a : (ZMod m)ˣ)
    (h2a : 2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m) ≠ 0) :
    Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| =
      Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| -
      Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| := by
  have hs1 : 2 * Real.sin (Real.pi * (a.val.val : ℝ) / m) ≠ 0 := sin_pi_unit_ne_zero (by omega) a
  have htrig : 2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m) =
      (2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)) * (2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)) := by
    have harg : Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m = 2 * (Real.pi * (a.val.val : ℝ) / m) := by
      push_cast; ring
    rw [harg, Real.sin_two_mul]
    have hc : (a.val.val : ℝ) * Real.pi / m = Real.pi * (a.val.val : ℝ) / m := by ring
    rw [hc]; ring
  have hcos_ne : 2 * Real.cos ((a.val.val : ℝ) * Real.pi / m) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at htrig; exact h2a htrig
  have hlog := congrArg (fun x : ℝ => Real.log |x|) htrig
  rw [abs_mul (2 * Real.cos _) (2 * Real.sin _),
      Real.log_mul (abs_ne_zero.mpr hcos_ne) (abs_ne_zero.mpr hs1)] at hlog
  linarith

private lemma char_sum_cos_four_dvd {m : ℕ} [NeZero m] (hm : 7 ≤ m) (h4 : 4 ∣ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
      -(∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
  let k := m / 2
  have hk_dvd : k ∣ m := ⟨2, by dsimp [k]; omega⟩
  have hk_pos : 0 < k := by dsimp [k]; omega
  have : NeZero k := ⟨hk_pos.ne'⟩
  have h2a_ne : ∀ a : (ZMod m)ˣ, 2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m) ≠ 0 := by
    intro a
    have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by dsimp [k]; omega)
    have harg : Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m = (a.val.val : ℝ) * Real.pi / k := by
      push_cast; rw [hm_eq]; field_simp [show (k : ℝ) ≠ 0 by positivity]
    rw [harg]
    have hmod : a.val.val % k = (ZMod.unitsMap hk_dvd a).val.val % k := by
      have h1 : (a.val.val : ZMod k) = ((ZMod.unitsMap hk_dvd a).val.val : ZMod k) := by
        simp [ZMod.unitsMap_val]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    have hne : |2 * Real.sin (((ZMod.unitsMap hk_dvd a).val.val : ℝ) * Real.pi / k)| ≠ 0 := by
      rw [mul_comm _ Real.pi]
      exact abs_ne_zero.mpr (sin_pi_unit_ne_zero (by dsimp [k]; omega) (ZMod.unitsMap hk_dvd a))
    rw [← abs_ne_zero, abs_sin_periodic_nat k a.val.val (ZMod.unitsMap hk_dvd a).val.val hmod]
    exact hne
  have hsplit : ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
      (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| : ℂ)) -
      (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [log_cos_eq_log_sin_sub (by omega) a (h2a_ne a)]
    push_cast; ring
  rw [hsplit]
  -- Show the first sum vanishes since sin(π * 2a / m) = sin(π * a / k) depends only on a mod k and k < m!
  have hvan : ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| : ℂ) = 0 := by
    have hnotfac : ¬ χ.FactorsThrough k := by
      intro hf; have hle : χ.conductor ≤ k := Nat.sInf_le hf; rw [hχ] at hle; dsimp [k] at hle; omega
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hk_dvd, SetLike.le_def] at hnotfac
    push Not at hnotfac
    obtain ⟨u, huk, huχ⟩ := hnotfac
    have huχ' : χ u ≠ 1 := fun h => huχ (Units.ext (by simpa using h))
    have hmul : χ u * (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| : ℂ)) =
        ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun a => ?_
      simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, mul_assoc]
      congr 2
      have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by dsimp [k]; omega)
      have harg : ∀ x : ℕ, Real.pi * ((2 * x : ℕ) : ℝ) / m = (x : ℝ) * Real.pi / k := by
        intro x; push_cast; rw [hm_eq]; field_simp [show (k : ℝ) ≠ 0 by positivity]
      rw [harg, harg]
      congr 1; congr 1
      apply abs_sin_periodic_nat
      have h1 : ((u * a).val.val : ZMod k) = (a.val.val : ZMod k) := by
        have hmap : ZMod.unitsMap hk_dvd (u * a) = ZMod.unitsMap hk_dvd a := by
          rw [map_mul, show ZMod.unitsMap hk_dvd u = 1 from huk, one_mul]
        have hval := congrArg Units.val hmap
        rw [ZMod.unitsMap_val, ZMod.unitsMap_val] at hval
        simpa [ZMod.cast_natCast hk_dvd] using hval
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h1).symm
    have : (χ u - 1) * ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| : ℂ) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr huχ')
  rw [hvan, zero_sub]

private lemma char_sum_cos_odd {m : ℕ} [NeZero m] (hm : 7 ≤ m) (hodd : _root_.Odd m)
    {χ : DirichletCharacter ℂ m} :
    let u2 : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hodd)
    ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
      (χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) *
        (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
  intro u2
  have hu2 : (u2 : ZMod m) = 2 := ZMod.coe_unitOfCoprime 2 _
  have h2a_eq : ∀ a : (ZMod m)ˣ,
      |2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m)| =
      |2 * Real.sin (Real.pi * ((u2 * a).val.val : ℝ) / m)| := by
    intro a
    rw [mul_comm Real.pi, mul_comm Real.pi]
    apply abs_sin_periodic_nat
    have h1 : ((2 * a.val.val : ℕ) : ZMod m) = ((u2 * a).val.val : ZMod m) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul, hu2]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  have h2a_ne : ∀ a : (ZMod m)ˣ, 2 * Real.sin (Real.pi * ((2 * a.val.val : ℕ) : ℝ) / m) ≠ 0 := by
    intro a
    rw [← abs_ne_zero, h2a_eq a]
    exact abs_ne_zero.mpr (sin_pi_unit_ne_zero (by omega) (u2 * a))
  have hsplit : ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
      (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((u2 * a).val.val : ℝ) / m)| : ℂ)) -
      (∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * (a.val.val : ℝ) / m)| : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [log_cos_eq_log_sin_sub (by omega) a (h2a_ne a), h2a_eq a]
    push_cast; ring
  have hshift : ∑ a : (ZMod m)ˣ, χ a * (Real.log |2 * Real.sin (Real.pi * ((u2 * a).val.val : ℝ) / m)| : ℂ) =
      χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) * ∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft u2) _ _ fun a => ?_
    simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, ← mul_assoc]
    have hinv : χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) * χ u2 = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [hinv, one_mul]
  rw [hsplit, hshift]
  ring

private lemma char_sum_cos_two_mul_odd {L m : ℕ} [NeZero L] [NeZero m]
    (h2L : 2 ∣ L) (hmL : m ∣ L) (hm : 7 ≤ m) (hodd : _root_.Odd m)
    {χ : DirichletCharacter ℂ m} :
    let u2 : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hodd)
    ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
      (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / (2 * m : ℕ))| : ℂ) =
      ((L.totient / m.totient : ℕ) : ℂ) * χ u2 *
        (∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ)) := by
  intro u2
  have hu2 : (u2 : ZMod m) = 2 := ZMod.coe_unitOfCoprime 2 _
  have hrewrite : ∀ a : (ZMod L)ˣ,
      Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / (2 * m : ℕ))| =
      Real.log |2 * Real.sin (Real.pi * ((u2⁻¹ * ZMod.unitsMap hmL a).val.val : ℝ) / m)| := by
    intro a
    have hodd_a : _root_.Odd a.val.val := by
      have hc := (ZMod.isUnit_iff_coprime a.val.val L).mp (by simp)
      exact Nat.coprime_two_right.mp (hc.coprime_dvd_right h2L)
    rw [abs_cos_two_mul_odd hodd hodd_a]
    congr 1
    rw [mul_comm Real.pi]
    apply abs_sin_periodic_nat
    have h1 : (((m + 1) / 2 * a.val.val : ℕ) : ZMod m) = ((u2⁻¹ * ZMod.unitsMap hmL a).val.val : ZMod m) := by
      have h2inv : (((m + 1) / 2 : ℕ) : ZMod m) = ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        have hmul2 : (u2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
          have hm2 : 2 * ((m + 1) / 2) = m + 1 := by rcases hodd with ⟨t, rfl⟩; omega
          have hcast : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = ((m + 1 : ℕ) : ZMod m) := by
            rw [← Nat.cast_ofNat, ← Nat.cast_mul, hm2]
          rw [hu2, hcast]; simp
        calc (((m + 1) / 2 : ℕ) : ZMod m)
            = ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hmul2, mul_one]
      have ha_map : (a.val.val : ZMod m) = (ZMod.unitsMap hmL a).val := by
        simp [ZMod.unitsMap_val]
      rw [Nat.cast_mul, h2inv, ha_map, ZMod.natCast_zmod_val, Units.val_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  simp_rw [hrewrite]
  rw [sum_unitsMap_fiber hmL (fun b => χ b * (Real.log |2 * Real.sin (Real.pi * ((u2⁻¹ * b).val.val : ℝ) / m)| : ℂ))]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u2⁻¹) _ _ fun b => ?_
  simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, ← mul_assoc]
  have hinv : χ u2 * χ (u2⁻¹ : (ZMod m)ˣ) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [hinv, one_mul]

/-! ### Part 4: Mobius inversion for primitive even character sums -/

open scoped Classical in
private noncomputable def evenChars (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  Finset.univ.filter (fun χ => χ (-1) = 1)

open scoped Classical in
private noncomputable def primEvenChars (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  Finset.univ.filter (fun χ => χ.IsPrimitive ∧ χ (-1) = 1)

private lemma mem_evenChars {d : ℕ} {χ : DirichletCharacter ℂ d} :
    χ ∈ evenChars d ↔ χ (-1) = 1 := by
  classical simp [evenChars]

private lemma mem_primEvenChars {d : ℕ} {χ : DirichletCharacter ℂ d} :
    χ ∈ primEvenChars d ↔ χ.IsPrimitive ∧ χ (-1) = 1 := by
  classical simp [primEvenChars]

private lemma two_mul_sum_evenChars (d j : ℕ) [NeZero d] :
    2 * ∑ χ ∈ evenChars d, χ (j : ZMod d) =
      (d.totient : ℂ) * ((if j % d = 1 % d then (1 : ℂ) else 0) +
        (if (j + 1) % d = 0 then (1 : ℂ) else 0)) := by
  classical
  have h1 : 2 * ∑ χ ∈ evenChars d, χ (j : ZMod d) =
      ∑ χ : DirichletCharacter ℂ d, (1 + χ (-1)) * χ (j : ZMod d) := by
    have hsplit : ∀ χ : DirichletCharacter ℂ d,
        (1 + χ (-1)) * χ (j : ZMod d) = if χ (-1) = 1 then 2 * χ (j : ZMod d) else 0 := by
      intro χ
      have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · rw [if_pos h, h]; ring
      · rw [if_neg (by rw [h]; norm_num), h]; ring
    simp_rw [hsplit, ← Finset.sum_filter, Finset.mul_sum]
    rfl
  rw [h1]
  have h2 : ∑ χ : DirichletCharacter ℂ d, (1 + χ (-1)) * χ (j : ZMod d) =
      (∑ χ : DirichletCharacter ℂ d, χ (j : ZMod d)) +
      (∑ χ : DirichletCharacter ℂ d, χ (-(j : ZMod d))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [add_mul, one_mul, ← map_mul]
    simp
  rw [h2, DirichletCharacter.sum_characters_eq ℂ (j : ZMod d),
      DirichletCharacter.sum_characters_eq ℂ (-(j : ZMod d))]
  have hcond1 : ((j : ZMod d) = 1) ↔ j % d = 1 % d := by
    rw [show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by simp, ZMod.natCast_eq_natCast_iff']
  have hcond2 : (-(j : ZMod d) = 1) ↔ (j + 1) % d = 0 := by
    have : -(j : ZMod d) = 1 ↔ ((j + 1 : ℕ) : ZMod d) = 0 := by
      push_cast; constructor <;> intro h <;> linear_combination -h
    rw [this, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  simp only [hcond1, hcond2]
  split_ifs <;> ring

private lemma sum_evenChars_eq_sum_divisors (m j : ℕ) [NeZero m] (hcop : j.Coprime m) :
    ∑ χ ∈ evenChars m, χ (j : ZMod m) =
      ∑ d ∈ m.divisors, ∑ ψ ∈ primEvenChars d, ψ (j : ZMod d) := by
  classical
  let σ : (Σ d : m.divisors, {ψ : DirichletCharacter ℂ d.val // ψ ∈ primEvenChars d.val}) →
      {χ : DirichletCharacter ℂ m // χ ∈ evenChars m} := fun ⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩ =>
    let hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    ⟨DirichletCharacter.changeLevel hdvd ψ, by
      rw [mem_evenChars]
      have hψe : ψ (-1) = 1 := (mem_primEvenChars.mp hψ).2
      have hu : IsUnit (-1 : ZMod m) := isUnit_one.neg
      rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hdvd hu.unit]
      have hcast : ((hu.unit : ZMod m).cast : ZMod d) = (-1 : ZMod d) := by
        rw [hu.unit_spec, ← ZMod.castHom_apply (h := hdvd) (R := ZMod d), map_neg, map_one]
      rw [hcast, hψe]⟩
  have hσ_bij : Function.Bijective σ := by
    constructor
    · rintro ⟨⟨d₁, hd₁⟩, ⟨ψ₁, hψ₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨ψ₂, hψ₂⟩⟩ heq
      have hval := congrArg Subtype.val heq
      dsimp [σ] at hval
      have hd₁_dvd : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1
      have hd₂_dvd : d₂ ∣ m := (Nat.mem_divisors.mp hd₂).1
      have hp₁ : ψ₁.IsPrimitive := (mem_primEvenChars.mp hψ₁).1
      have hp₂ : ψ₂.IsPrimitive := (mem_primEvenChars.mp hψ₂).1
      have hc₁ : (DirichletCharacter.changeLevel hd₁_dvd ψ₁).conductor = d₁ := by
        rw [DirichletCharacter.conductor_changeLevel, hp₁]
      have hc₂ : (DirichletCharacter.changeLevel hd₂_dvd ψ₂).conductor = d₂ := by
        rw [DirichletCharacter.conductor_changeLevel, hp₂]
      have hd_eq : d₁ = d₂ := by rw [← hc₁, hval, hc₂]
      subst hd_eq
      have hψ_eq : ψ₁ = ψ₂ := by
        have : NeZero d₁ := ⟨(Nat.pos_of_mem_divisors hd₁).ne'⟩
        ext u
        obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hd₁_dvd u
        have hv_eq := congrArg (fun fn : DirichletCharacter ℂ m => fn v) hval
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd ψ₁ hd₁_dvd v,
            DirichletCharacter.changeLevel_eq_cast_of_dvd ψ₂ hd₁_dvd v] at hv_eq
        have hcast : ((v : ZMod m).cast : ZMod d₁) = u := by
          rw [← ZMod.unitsMap_val hd₁_dvd v, hv]
        rwa [hcast] at hv_eq
      subst hψ_eq; rfl
    · rintro ⟨χ, hχ⟩
      let d := χ.conductor
      have hd_dvd : d ∣ m := DirichletCharacter.conductor_dvd_level χ
      have hd_mem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, NeZero.ne m⟩
      let ψ := χ.primitiveCharacter
      have hψ_prim : ψ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
      have hψ_eq : DirichletCharacter.changeLevel hd_dvd ψ = χ :=
        DirichletCharacter.changeLevel_primitiveCharacter χ
      have hψ_even : ψ (-1) = 1 := by
        have hχe : χ (-1) = 1 := mem_evenChars.mp hχ
        rw [← hψ_eq] at hχe
        have hu : IsUnit (-1 : ZMod m) := isUnit_one.neg
        rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd_dvd hu.unit] at hχe
        have hcast : ((hu.unit : ZMod m).cast : ZMod d) = (-1 : ZMod d) := by
          rw [hu.unit_spec, ← ZMod.castHom_apply (h := hd_dvd) (R := ZMod d), map_neg, map_one]
        rwa [hcast] at hχe
      refine ⟨⟨⟨d, hd_mem⟩, ⟨ψ, mem_primEvenChars.mpr ⟨hψ_prim, hψ_even⟩⟩⟩, ?_⟩
      exact Subtype.ext hψ_eq
  rw [← Finset.sum_coe_sort (evenChars m) (fun χ => χ (j : ZMod m))]
  rw [← Fintype.sum_bijective σ hσ_bij
    (fun x => x.2.val (j : ZMod x.1.val))
    (fun x => x.val (j : ZMod m))
    (fun x => by
      rcases x with ⟨⟨d, hd⟩, ⟨ψ, hψ⟩⟩
      dsimp [σ]
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hu : IsUnit (j : ZMod m) := (ZMod.isUnit_iff_coprime j m).mpr hcop
      rw [← hu.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hdvd hu.unit]
      have hcast : ((hu.unit : ZMod m).cast : ZMod d) = (j : ZMod d) := by
        rw [hu.unit_spec, ZMod.cast_natCast hdvd]
      rw [hcast])]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort m.divisors (fun d => ∑ ψ ∈ primEvenChars d, ψ (j : ZMod d))]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finset.sum_coe_sort (primEvenChars d.val) (fun ψ => ψ (j : ZMod d.val))

private lemma two_mul_sum_primEvenChars_eq_S (m j : ℕ) [NeZero m] (hcop : j.Coprime m) :
    2 * ∑ χ ∈ primEvenChars m, χ (j : ZMod m) = (S m j : ℂ) := by
  let f : ℕ → ℂ := fun d => if d = 0 then 0 else if d ∣ m then 2 * ∑ ψ ∈ primEvenChars d, ψ (j : ZMod d) else 0
  let g : ℕ → ℂ := fun d => if d = 0 then 0 else if d ∣ m then 2 * ∑ ψ ∈ evenChars d, ψ (j : ZMod d) else 0
  have hfg : ∀ n : ℕ, n ∣ m → g n = ∑ d ∈ n.divisors, f d := by
    intro n hn
    have hn0 : n ≠ 0 := fun h0 => by rw [h0] at hn; exact NeZero.ne m (zero_dvd_iff.mp hn)
    have : NeZero n := ⟨hn0⟩
    have hcop_n : j.Coprime n := hcop.coprime_dvd_right hn
    dsimp [g]
    rw [if_neg hn0, if_pos hn, sum_evenChars_eq_sum_divisors n j hcop_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    dsimp [f]
    rw [if_neg hd0, if_pos (dvd_trans hdn hn)]
  -- Direct Mobius inversion on divisors of m
  have hmob : ∀ n : ℕ, ∑ k ∈ n.divisors, ArithmeticFunction.moebius k = if n = 1 then 1 else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp
    have h := congrArg (fun fn : ArithmeticFunction ℤ => fn n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at h
    have hcongr : ∑ x ∈ n.divisors, ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / x)) =
        ∑ x ∈ n.divisors, ArithmeticFunction.moebius x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_dvd : x ∣ n := (Nat.mem_divisors.mp hx).1
      have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
      have hdiv_ne : n / x ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hx_dvd) hx_pos).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    rwa [hcongr] at h
  have hinv : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℂ) * g d = f m := by
    have h1 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℂ) * g d =
        ∑ d ∈ m.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (m / d) : ℂ) * f e := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hfg d (Nat.mem_divisors.mp hd).1, Finset.mul_sum]
    rw [h1]
    have hswap : (∑ d ∈ m.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (m / d) : ℂ) * f e) =
        ∑ e ∈ m.divisors, (∑ k ∈ (m / e).divisors, (ArithmeticFunction.moebius k : ℂ)) * f e := by
      let P1 := m.divisors.sigma (fun d => d.divisors)
      let P2 := m.divisors.sigma (fun e => (m / e).divisors)
      have hP1 : ∑ d ∈ m.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (m / d) : ℂ) * f e =
          ∑ x ∈ P1, (ArithmeticFunction.moebius (m / x.1) : ℂ) * f x.2 :=
        Finset.sum_sigma' m.divisors (fun d => d.divisors)
          (fun d e => (ArithmeticFunction.moebius (m / d) : ℂ) * f e)
      rw [hP1]
      have hfin : ∑ x ∈ P2, (ArithmeticFunction.moebius x.2 : ℂ) * f x.1 =
          ∑ e ∈ m.divisors, (∑ k ∈ (m / e).divisors, (ArithmeticFunction.moebius k : ℂ)) * f e := by
        rw [(Finset.sum_sigma' m.divisors (fun e => (m / e).divisors)
          (fun e k => (ArithmeticFunction.moebius k : ℂ) * f e)).symm]
        refine Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
      rw [← hfin]
      refine Finset.sum_bij (fun x _ => ⟨x.2, m / x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨d, e⟩ hx
        simp only [P1, P2, Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
        rcases hx with ⟨⟨hdm, hm0⟩, ⟨hed, hd0⟩⟩
        have he0 : e ≠ 0 := fun h0 => by rw [h0] at hed; exact hd0 (zero_dvd_iff.mp hed)
        refine ⟨⟨dvd_trans hed hdm, hm0⟩, ?_, Nat.div_ne_zero_iff.mpr ⟨he0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (dvd_trans hed hdm)⟩⟩
        rcases hdm with ⟨k, rfl⟩
        rcases hed with ⟨q, rfl⟩
        rw [show e * q * k / (e * q) = k by rw [Nat.mul_div_cancel_left _ (by omega)],
            show e * q * k / e = q * k by rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]]
        exact dvd_mul_left k q
      · rintro ⟨d₁, e₁⟩ hx₁ ⟨d₂, e₂⟩ hx₂ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨he, hk⟩
        subst he
        simp only [P1, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
        have hd₁ : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hx₁.1.1
        have hd₂ : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hx₂.1.1
        have hkpos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx₁.1.2) hx₁.1.1) (Nat.pos_of_ne_zero hx₁.2.2)
        have hdeq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hkpos (by rw [hd₁, heq_iff_eq.mp hk, hd₂])
        subst hdeq; rfl
      · rintro ⟨e, k⟩ hx
        simp only [P1, P2, Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
        rcases hx with ⟨⟨hem, hm0⟩, ⟨hkme, hme0⟩⟩
        have he0 : e ≠ 0 := fun h0 => by rw [h0] at hem; exact hm0 (zero_dvd_iff.mp hem)
        have hk0 : k ≠ 0 := fun h0 => by rw [h0] at hkme; exact hme0 (zero_dvd_iff.mp hkme)
        have hkm : k ∣ m := dvd_trans hkme (Nat.div_dvd_of_dvd hem)
        let d := m / k
        have hdk : d * k = m := Nat.div_mul_cancel hkm
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdk; exact hm0 hdk.symm
        have hed : e ∣ d := by
          rcases hem with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0)] at hkme
          rcases hkme with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0)
          calc d * k = m := hdk
            _ = e * (k * r) := by rw [hq, hr]
            _ = e * r * k := by ring
        refine ⟨⟨d, e⟩, ⟨⟨⟨k, hdk.symm⟩, hm0⟩, ⟨hed, hd0⟩⟩, ?_⟩
        ext
        · rfl
        · exact heq_of_eq (by rw [← hdk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)])
      · intro x _; rfl
    rw [hswap]
    have hinner : ∀ e ∈ m.divisors,
        (∑ k ∈ (m / e).divisors, (ArithmeticFunction.moebius k : ℂ)) * f e =
          if e = m then f m else 0 := by
      intro e he
      have hem : e ∣ m := (Nat.mem_divisors.mp he).1
      have hcast : ∑ k ∈ (m / e).divisors, (ArithmeticFunction.moebius k : ℂ) =
          ((∑ k ∈ (m / e).divisors, ArithmeticFunction.moebius k : ℤ) : ℂ) := by push_cast; rfl
      rw [hcast, hmob (m / e)]
      by_cases heq : e = m
      · rcases heq with rfl
        rw [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne e)), if_pos rfl, if_pos rfl]
        simp
      · have hne1 : m / e ≠ 1 := by
          intro h1
          have := Nat.mul_div_cancel' hem
          rw [h1, mul_one] at this
          exact heq this
        rw [if_neg hne1, if_neg heq]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
        if_pos (Nat.mem_divisors.mpr ⟨dvd_refl m, NeZero.ne m⟩)]
  have hfm : f m = 2 * ∑ χ ∈ primEvenChars m, χ (j : ZMod m) := by
    dsimp [f]; rw [if_neg (NeZero.ne m), if_pos (dvd_refl m)]
  rw [← hfm, ← hinv]
  unfold S
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have : NeZero d := ⟨hd0⟩
  dsimp [g]
  rw [if_neg hd0, if_pos hdm, two_mul_sum_evenChars d j]
  split_ifs <;> ring

/-! ### Part 5: Assembly of H1 -/

theorem h1_proof : OMA.R_mo_253899_R1.H1 := by
  intro M N hM4 hN4 hprod m hm hhigh
  have : NeZero m := ⟨by omega⟩
  let L : ℕ := 2 * (((M + N).toFinset.lcm id).lcm m)
  have hm_dvd_lcm : m ∣ ((M + N).toFinset.lcm id).lcm m := Nat.dvd_lcm_right _ _
  have hmL : m ∣ L := dvd_mul_of_dvd_right hm_dvd_lcm 2
  have h2mL : 2 * m ∣ L := Nat.mul_dvd_mul_left 2 hm_dvd_lcm
  have h2L : 2 ∣ L := dvd_mul_right 2 _
  have hLpos : 0 < L := by
    have : 2 * m ≤ L := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (by
        intro h0
        have := Finset.lcm_eq_zero_iff.mp h0
        rcases this with ⟨n, hn, hn0⟩
        dsimp at hn0
        have hmem : n ∈ M ∨ n ∈ N := by simpa using Multiset.mem_toFinset.mp hn
        rcases hmem with h | h
        · have := hM4 n h; omega
        · have := hN4 n h; omega) (by omega)))) h2mL
    omega
  have : NeZero L := ⟨hLpos.ne'⟩
  have hML : ∀ n ∈ M, 2 * n ∣ L := by
    intro n hn
    apply Nat.mul_dvd_mul_left 2
    exact dvd_trans (Finset.dvd_lcm (show n ∈ (M + N).toFinset by simp [hn])) (Nat.dvd_lcm_left _ _)
  have hNL : ∀ n ∈ N, 2 * n ∣ L := by
    intro n hn
    apply Nat.mul_dvd_mul_left 2
    exact dvd_trans (Finset.dvd_lcm (show n ∈ (M + N).toFinset by simp [hn])) (Nat.dvd_lcm_left _ _)
  have hMN4 : ∀ n ∈ (M + N).toFinset, 4 ≤ n := by
    intro n hn
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hn) with h | h
    · exact hM4 n h
    · exact hN4 n h
  have hMNL : ∀ n ∈ (M + N).toFinset, 2 * n ∣ L := by
    intro n hn
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hn) with h | h
    · exact hML n h
    · exact hNL n h
  -- Master projection identity for any primitive even character χ mod m
  have hmaster : ∀ χ ∈ primEvenChars m,
      ∑ n ∈ (M + N).toFinset, (delta M N n : ℂ) *
        (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
          (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ)) = 0 := by
    intro χ _
    have hzero : ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
        ((∑ n ∈ (M + N).toFinset, (delta M N n : ℝ) *
          Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℝ) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hcop : a.val.val.Coprime L := (ZMod.isUnit_iff_coprime a.val.val L).mp (by simp)
      rw [galois_log_sum_zero hLpos hM4 hN4 hML hNL hprod hcop]
      simp
    rw [← hzero]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Only terms with level n = m survive
  have hvan_ne : ∀ χ ∈ primEvenChars m, ∀ n ∈ (M + N).toFinset, level n ≠ m →
      (delta M N n : ℂ) * (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
        (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ)) = 0 := by
    intro χ hχ n hn hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [proj_eq_zero_of_level_lt h2L hmL (hMN4 n hn) (hMNL n hn) hlt (mem_primEvenChars.mp hχ).1, mul_zero]
    · have hcnt := hhigh n hgt
      simp [delta, hcnt]
  constructor
  · -- Case 4 ∣ m
    intro h4
    have hdelta_zero : ∀ χ ∈ primEvenChars m, (delta M N m : ℂ) = 0 := by
      intro χ hχ
      have hχp : χ.IsPrimitive := (mem_primEvenChars.mp hχ).1
      have hχe : χ (-1) = 1 := (mem_primEvenChars.mp hχ).2
      have hm_only : ∀ n ∈ (M + N).toFinset, level n = m → n = m := by
        intro n _ hlev
        unfold level at hlev
        split_ifs at hlev with h42 <;> omega
      have hms := hmaster χ hχ
      by_cases hm_mem : m ∈ (M + N).toFinset
      · have hsingle : ∑ n ∈ (M + N).toFinset, (delta M N n : ℂ) *
            (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
              (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ)) =
            (delta M N m : ℂ) * (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
              (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ)) := by
          refine Finset.sum_eq_single m ?_ (fun h => absurd hm_mem h)
          intro n hn hnm
          exact hvan_ne χ hχ n hn (fun hlev => hnm (hm_only n hn hlev))
        rw [hsingle] at hms
        have hproj : ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
            (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
            ((L.totient / m.totient : ℕ) : ℂ) *
              (-(∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ))) := by
          have hrew : ∀ a : (ZMod L)ˣ,
              Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| =
              Real.log |2 * Real.cos (((ZMod.unitsMap hmL a).val.val : ℝ) * Real.pi / m)| := by
            intro a
            congr 1
            apply abs_cos_periodic_nat
            have h1 : (a.val.val : ZMod m) = ((ZMod.unitsMap hmL a).val.val : ZMod m) := by
              simp [ZMod.unitsMap_val]
            exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
          simp_rw [hrew]
          rw [sum_unitsMap_fiber hmL (fun b => χ b * (Real.log |2 * Real.cos ((b.val.val : ℝ) * Real.pi / m)| : ℂ))]
          rw [char_sum_cos_four_dvd hm h4 hχp]
        rw [hproj] at hms
        have hne_fac : ((L.totient / m.totient : ℕ) : ℂ) *
            (-(∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ))) ≠ 0 :=
          mul_ne_zero (totient_div_ne_zero hmL) (neg_ne_zero.mpr (log_sin_char_sum_ne_zero (by omega) hχp hχe))
        exact (mul_eq_zero.mp hms).resolve_right hne_fac
      · have hmM : m ∉ M := fun h => hm_mem (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl h)))
        have hmN : m ∉ N := fun h => hm_mem (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h)))
        simp [delta, Multiset.count_eq_zero.mpr hmM, Multiset.count_eq_zero.mpr hmN]
    have hC : ((S m 1 * delta M N m : ℤ) : ℂ) = 0 := by
      push_cast
      rw [← two_mul_sum_primEvenChars_eq_S m 1 (Nat.coprime_one_left m)]
      rw [mul_assoc, Finset.sum_mul]
      have h0 : ∑ χ ∈ primEvenChars m, χ ((1 : ℕ) : ZMod m) * (delta M N m : ℂ) = 0 :=
        Finset.sum_eq_zero fun χ hχ => by rw [hdelta_zero χ hχ, mul_zero]
      rw [h0, mul_zero]
    change S m 1 * delta M N m = 0
    exact_mod_cast hC
  · -- Case Odd m
    intro hodd
    let u2 : (ZMod m)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hodd)
    have hu2 : (u2 : ZMod m) = 2 := ZMod.coe_unitOfCoprime 2 _
    have hrel : ∀ χ ∈ primEvenChars m,
        (χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ) = 0 := by
      intro χ hχ
      have hχp : χ.IsPrimitive := (mem_primEvenChars.mp hχ).1
      have hχe : χ (-1) = 1 := (mem_primEvenChars.mp hχ).2
      have hm_only : ∀ n ∈ (M + N).toFinset, level n = m → n = m ∨ n = 2 * m := by
        intro n _ hlev
        unfold level at hlev
        split_ifs at hlev with h42
        · right; omega
        · left; omega
      have hms := hmaster χ hχ
      have hne_m2m : m ≠ 2 * m := by omega
      have hpair_sum : ∑ n ∈ (M + N).toFinset, (delta M N n : ℂ) *
            (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
              (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ)) =
          (delta M N m : ℂ) * (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
            (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ)) +
          (delta M N (2 * m) : ℂ) * (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
            (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / (2 * m : ℕ))| : ℂ)) := by
        let f := fun n : ℕ => (delta M N n : ℂ) * (∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
          (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / n)| : ℂ))
        change ∑ n ∈ (M + N).toFinset, f n = f m + f (2 * m)
        rw [← Finset.sum_pair hne_m2m]
        refine Finset.sum_subset_zero_on_sdiff (s₁ := (M + N).toFinset ∩ {m, 2 * m})
          (s₂ := (M + N).toFinset) Finset.inter_subset_left ?_ (fun _ _ => rfl) |>.symm.trans ?_
        · intro n hn
          rw [Finset.mem_sdiff, Finset.mem_inter] at hn
          have hnot : n ≠ m ∧ n ≠ 2 * m := by
            constructor <;> intro h <;> exact hn.2 ⟨hn.1, by simp [h]⟩
          exact hvan_ne χ hχ n hn.1 (fun hlev => by rcases hm_only n hn.1 hlev with rfl | rfl <;> tauto)
        · refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right ?_ (fun _ _ => rfl)
          intro n hn
          rw [Finset.mem_sdiff, Finset.mem_inter] at hn
          have hnotMN : n ∉ (M + N).toFinset := fun h => hn.2 ⟨h, hn.1⟩
          have hnM : n ∉ M := fun h => hnotMN (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl h)))
          have hnN : n ∉ N := fun h => hnotMN (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h)))
          simp [f, delta, Multiset.count_eq_zero.mpr hnM, Multiset.count_eq_zero.mpr hnN]
      rw [hpair_sum] at hms
      have hproj1 : ∑ a : (ZMod L)ˣ, χ (ZMod.unitsMap hmL a) *
          (Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| : ℂ) =
          ((L.totient / m.totient : ℕ) : ℂ) * (χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) *
            (∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ)) := by
        have hrew : ∀ a : (ZMod L)ˣ,
            Real.log |2 * Real.cos ((a.val.val : ℝ) * Real.pi / m)| =
            Real.log |2 * Real.cos (((ZMod.unitsMap hmL a).val.val : ℝ) * Real.pi / m)| := by
          intro a; congr 1; apply abs_cos_periodic_nat
          have h1 : (a.val.val : ZMod m) = ((ZMod.unitsMap hmL a).val.val : ZMod m) := by
            simp [ZMod.unitsMap_val]
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
        simp_rw [hrew]
        rw [sum_unitsMap_fiber hmL (fun b => χ b * (Real.log |2 * Real.cos ((b.val.val : ℝ) * Real.pi / m)| : ℂ)),
            char_sum_cos_odd hm hodd, mul_assoc]
      have hproj2 := char_sum_cos_two_mul_odd h2L hmL hm hodd (χ := χ)
      rw [hproj1, hproj2] at hms
      set T := ∑ b : (ZMod m)ˣ, χ b * (Real.log |2 * Real.sin (Real.pi * (b.val.val : ℝ) / m)| : ℂ)
      have hfactor : ((L.totient / m.totient : ℕ) : ℂ) * T *
          ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) = 0 := by
        linear_combination hms
      have hne_fac : ((L.totient / m.totient : ℕ) : ℂ) * T ≠ 0 :=
        mul_ne_zero (totient_div_ne_zero hmL) (log_sin_char_sum_ne_zero (by omega) hχp hχe)
      exact (mul_eq_zero.mp hfactor).resolve_left hne_fac
    -- Helper: summing χ(a⁻¹) = summing χ(a) over primEvenChars m
    have hinv_mem : ∀ χ, χ ∈ primEvenChars m → χ⁻¹ ∈ primEvenChars m := by
      intro χ hχ
      rw [mem_primEvenChars] at hχ ⊢
      refine ⟨?_, ?_⟩
      · rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
        have hcond : χ⁻¹.conductor = χ.conductor := by
          apply le_antisymm
          · apply Nat.sInf_le
            show χ⁻¹.FactorsThrough χ.conductor
            have hfac := DirichletCharacter.factorsThrough_conductor χ
            rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (DirichletCharacter.conductor_dvd_level χ)] at hfac ⊢
            intro x hx
            have h1 : χ (x : ZMod m) = 1 := congrArg Units.val (hfac hx)
            change (MulChar.toUnitHom χ⁻¹) x = 1
            apply Units.ext
            change χ⁻¹ (x : ZMod m) = 1
            rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv', h1, inv_one]
          · apply Nat.sInf_le
            show χ.FactorsThrough χ⁻¹.conductor
            have hfac := DirichletCharacter.factorsThrough_conductor χ⁻¹
            rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (DirichletCharacter.conductor_dvd_level χ⁻¹)] at hfac ⊢
            intro x hx
            have h1 : χ⁻¹ (x : ZMod m) = 1 := congrArg Units.val (hfac hx)
            rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv'] at h1
            change (MulChar.toUnitHom χ) x = 1
            apply Units.ext
            change χ (x : ZMod m) = 1
            exact inv_eq_one.mp h1
        rw [hcond, hχ.1]
      · rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv', hχ.2, inv_one]
    have hsum_inv : ∀ a : (ZMod m)ˣ,
        ∑ χ ∈ primEvenChars m, χ ((a⁻¹ : (ZMod m)ˣ) : ZMod m) = ∑ χ ∈ primEvenChars m, χ a := by
      intro a
      refine Finset.sum_bij (fun χ _ => χ⁻¹) (fun χ hχ => hinv_mem χ hχ)
        (fun χ₁ _ χ₂ _ h => inv_injective h)
        (fun χ hχ => ⟨χ⁻¹, hinv_mem χ hχ, inv_inv χ⟩) ?_
      intro χ _
      have hmul : χ (a : ZMod m) * χ ((a⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
      exact eq_inv_of_mul_eq_one_right hmul
    have hcop2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
    have hcop4 : Nat.Coprime 4 m := by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_left 2
    have hS1 : 2 * ∑ χ ∈ primEvenChars m, (1 : ℂ) = (S m 1 : ℂ) := by
      simpa using two_mul_sum_primEvenChars_eq_S m 1 (Nat.coprime_one_left m)
    have hS2 : 2 * ∑ χ ∈ primEvenChars m, χ u2 = (S m 2 : ℂ) := by
      have h := two_mul_sum_primEvenChars_eq_S m 2 hcop2
      simpa [hu2] using h
    have hS4 : 2 * ∑ χ ∈ primEvenChars m, χ ((u2 ^ 2 : (ZMod m)ˣ) : ZMod m) = (S m 4 : ℂ) := by
      have hu4 : ((u2 ^ 2 : (ZMod m)ˣ) : ZMod m) = ((4 : ℕ) : ZMod m) := by
        rw [Units.val_pow_eq_pow_val, hu2]; norm_num
      have h := two_mul_sum_primEvenChars_eq_S m 4 hcop4
      rw [← hu4] at h
      exact h
    have hu2_inv_mul : ∀ χ : DirichletCharacter ℂ m, χ u2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := fun χ => by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    constructor
    · -- First odd equation: multiply hrel by 2 * (χ u2 - 1) and sum
      have hsum0 : ∑ χ ∈ primEvenChars m, 2 * (χ u2 - 1) *
          ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun χ hχ => by rw [hrel χ hχ, mul_zero]
      have hexp : ∑ χ ∈ primEvenChars m, 2 * (χ u2 - 1) *
          ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) =
          ((2 * (S m 1 - S m 2) * delta M N m + (S m 4 - S m 2) * delta M N (2 * m) : ℤ) : ℂ) := by
        have hterm : ∀ χ ∈ primEvenChars m,
            2 * (χ u2 - 1) * ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) =
            (2 * (2 - χ u2 - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m))) * (delta M N m : ℂ) +
            (2 * (χ ((u2 ^ 2 : (ZMod m)ˣ) : ZMod m) - χ u2)) * (delta M N (2 * m) : ℂ) := by
          intro χ _
          have hsq : χ u2 * χ u2 = χ ((u2 ^ 2 : (ZMod m)ˣ) : ZMod m) := by
            rw [← map_mul, ← Units.val_mul, ← sq]
          linear_combination 2 * (delta M N m : ℂ) * (hu2_inv_mul χ) + 2 * (delta M N (2 * m) : ℂ) * hsq
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hA : ∑ χ ∈ primEvenChars m, 2 * (2 - χ u2 - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m)) =
            2 * ((S m 1 : ℂ) - (S m 2 : ℂ)) := by
          have h1 : ∀ χ : DirichletCharacter ℂ m, 2 * (2 - χ u2 - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m)) =
              (4 : ℂ) - 2 * χ u2 - 2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) := fun _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum_inv u2]
          have h4 : ∑ _χ ∈ primEvenChars m, (4 : ℂ) = 2 * (2 * ∑ _χ ∈ primEvenChars m, (1 : ℂ)) := by
            simp [Finset.sum_const]; ring
          rw [h4, hS1, hS2]; ring
        have hB : ∑ χ ∈ primEvenChars m, 2 * (χ ((u2 ^ 2 : (ZMod m)ˣ) : ZMod m) - χ u2) =
            (S m 4 : ℂ) - (S m 2 : ℂ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hS4, hS2]
        rw [hA, hB]; push_cast; ring
      rw [hexp] at hsum0
      change 2 * (S m 1 - S m 2) * delta M N m + (S m 4 - S m 2) * delta M N (2 * m) = 0
      exact_mod_cast hsum0
    · -- Second odd equation: multiply hrel by 2 * χ(u2⁻¹) and sum
      have hsum0 : ∑ χ ∈ primEvenChars m, 2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) *
          ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun χ hχ => by rw [hrel χ hχ, mul_zero]
      have hexp : ∑ χ ∈ primEvenChars m, 2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) *
          ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) =
          (((S m 4 - S m 2) * delta M N m + S m 1 * delta M N (2 * m) : ℤ) : ℂ) := by
        have hterm : ∀ χ ∈ primEvenChars m,
            2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) *
              ((χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (delta M N m : ℂ) + χ u2 * (delta M N (2 * m) : ℂ)) =
            (2 * (χ (((u2 ^ 2)⁻¹ : (ZMod m)ˣ) : ZMod m) - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m))) * (delta M N m : ℂ) +
            (2 * (1 : ℂ)) * (delta M N (2 * m) : ℂ) := by
          intro χ _
          have hsq : χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) =
              χ (((u2 ^ 2)⁻¹ : (ZMod m)ˣ) : ZMod m) := by
            rw [← map_mul, ← Units.val_mul, ← mul_inv, ← sq]
          linear_combination 2 * (delta M N (2 * m) : ℂ) * (hu2_inv_mul χ) + 2 * (delta M N m : ℂ) * hsq
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        have hA : ∑ χ ∈ primEvenChars m, 2 * (χ (((u2 ^ 2)⁻¹ : (ZMod m)ˣ) : ZMod m) - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m)) =
            (S m 4 : ℂ) - (S m 2 : ℂ) := by
          have h1 : ∀ χ : DirichletCharacter ℂ m,
              2 * (χ (((u2 ^ 2)⁻¹ : (ZMod m)ˣ) : ZMod m) - χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m)) =
              2 * χ (((u2 ^ 2)⁻¹ : (ZMod m)ˣ) : ZMod m) - 2 * χ ((u2⁻¹ : (ZMod m)ˣ) : ZMod m) := fun _ => by ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum_inv (u2 ^ 2), hsum_inv u2, hS4, hS2]
        have hB : ∑ _χ ∈ primEvenChars m, (2 : ℂ) * 1 = (S m 1 : ℂ) := by
          rw [← Finset.mul_sum, hS1]
        rw [hA, hB]; push_cast; ring
      rw [hexp] at hsum0
      change (S m 4 - S m 2) * delta M N m + S m 1 * delta M N (2 * m) = 0
      exact_mod_cast hsum0

end OMA.P_mo_253899_R1_H1

theorem OMA.solution : OMA.R_mo_253899_R1.H1 := OMA.P_mo_253899_R1_H1.h1_proof
