import OMAReductions.R_mo_253899_R1

-- Step mo-253899.R1.H3: hypothesis H3 of reduction mo-253899.R1
-- Credit: @leandromusser

namespace OMA.P_mo_253899_R1_H3

open OMA.S_mo_253899

private structure Q5 where
  re : ℚ
  im : ℚ
deriving DecidableEq

private def Q5.mul (z w : Q5) : Q5 :=
  ⟨z.re * w.re + 5 * z.im * w.im, z.re * w.im + z.im * w.re⟩

private def Q5.one : Q5 := ⟨1, 0⟩

private def Q5.pow (z : Q5) : ℕ → Q5
  | 0 => Q5.one
  | n + 1 => Q5.mul (Q5.pow z n) z

private noncomputable def Q5.eval (z : Q5) : ℝ :=
  (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 5

private def Q5.norm (z : Q5) : ℚ :=
  z.re ^ 2 - 5 * z.im ^ 2

private lemma Q5.eval_one : Q5.one.eval = 1 := by
  simp [Q5.one, Q5.eval]

private lemma Q5.eval_mul (z w : Q5) : (Q5.mul z w).eval = z.eval * w.eval := by
  simp only [Q5.mul, Q5.eval]
  push_cast
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  linear_combination -(z.im : ℝ) * (w.im : ℝ) * h5

private lemma Q5.eval_pow (z : Q5) (n : ℕ) : (Q5.pow z n).eval = z.eval ^ n := by
  induction n with
  | zero => simp [Q5.pow, Q5.eval_one]
  | succ n ih => rw [Q5.pow, Q5.eval_mul, ih, pow_succ]

private lemma Q5.norm_one : Q5.one.norm = 1 := by
  simp [Q5.one, Q5.norm]

private lemma Q5.norm_mul (z w : Q5) : (Q5.mul z w).norm = z.norm * w.norm := by
  simp only [Q5.mul, Q5.norm]
  ring

private lemma Q5.norm_pow (z : Q5) (n : ℕ) : (Q5.pow z n).norm = z.norm ^ n := by
  induction n with
  | zero => simp [Q5.pow, Q5.norm_one]
  | succ n ih => rw [Q5.pow, Q5.norm_mul, ih, pow_succ]

private lemma sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
    calc (q.num : ℚ) = (q.num : ℚ) / (q.den : ℚ) * (q.den : ℚ) := (div_mul_cancel₀ _ hden).symm
      _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]
  have hsq : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
    rw [hq, mul_pow, h]
  have hint : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by exact_mod_cast hsq
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((5 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hint
    exact_mod_cast this
  have hne0 : q.num.natAbs ≠ 0 := by
    intro hz
    rw [hz] at hnat
    have : q.den = 0 := by nlinarith
    exact q.den_ne_zero this
  have hfac := congrArg (fun m : ℕ => m.factorization 5) hnat
  have hp5 : Nat.Prime 5 := by decide
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (by norm_num) (pow_ne_zero 2 q.den_ne_zero),
      Finsupp.add_apply, hp5.factorization_self,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  omega

private lemma Q5.eval_injective : Function.Injective Q5.eval := by
  intro z w h
  simp only [Q5.eval] at h
  by_cases him : z.im = w.im
  · have hre : (z.re : ℝ) = (w.re : ℝ) := by rw [him] at h; linarith
    have hre' : z.re = w.re := by exact_mod_cast hre
    cases z; cases w; simp_all
  · exfalso
    have hdiff : ((z.im - w.im : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr him
    let q : ℚ := (w.re - z.re) / (z.im - w.im)
    have hsq5 : Real.sqrt 5 = (q : ℝ) := by
      have h1 : ((z.im - w.im : ℚ) : ℝ) * Real.sqrt 5 = ((w.re - z.re : ℚ) : ℝ) := by
        push_cast; linarith
      have h2 : (q : ℝ) = ((w.re - z.re : ℚ) : ℝ) / ((z.im - w.im : ℚ) : ℝ) := by
        simp [q]
      rw [h2, eq_div_iff hdiff, mul_comm]
      exact h1
    have h5 : (q : ℝ) ^ 2 = 5 := by
      rw [← hsq5, Real.sq_sqrt (by norm_num)]
    exact sq_ne_five q (by exact_mod_cast h5)

private lemma c4_sq : (2 * Real.cos (Real.pi / 4)) ^ 2 = 2 := by
  rw [Real.cos_pi_div_four]
  have h : 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by ring
  rw [h, Real.sq_sqrt (by norm_num)]

private lemma c6_sq : (2 * Real.cos (Real.pi / 6)) ^ 2 = 3 := by
  rw [Real.cos_pi_div_six]
  have h : 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 := by ring
  rw [h, Real.sq_sqrt (by norm_num)]

private lemma c5_val : 2 * Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 2 := by
  set x := Real.cos (Real.pi / 5)
  have h32 : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
    have : 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) := by ring
    rw [this, Real.cos_pi_sub]
  have hcos3 : Real.cos (3 * (Real.pi / 5)) = 4 * x ^ 3 - 3 * x := by
    have : 3 * (Real.pi / 5) = 2 * (Real.pi / 5) + (Real.pi / 5) := by ring
    rw [this, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have hs : Real.sin (Real.pi / 5) ^ 2 = 1 - x ^ 2 := by
      simpa [x] using Real.sin_sq (Real.pi / 5)
    change (2 * x ^ 2 - 1) * x - 2 * Real.sin (Real.pi / 5) * x * Real.sin (Real.pi / 5) =
      4 * x ^ 3 - 3 * x
    linear_combination -2 * x * hs
  have hcos2 : Real.cos (2 * (Real.pi / 5)) = 2 * x ^ 2 - 1 := by
    simpa [x] using Real.cos_two_mul (Real.pi / 5)
  have hpoly : (x + 1) * (4 * x ^ 2 - 2 * x - 1) = 0 := by
    nlinarith [h32, hcos3, hcos2]
  have hgt : (1 : ℝ) / 2 < x := by
    have hlt : Real.pi / 5 < Real.pi / 3 := by linarith [Real.pi_pos]
    have hpos : 0 ≤ Real.pi / 5 := by linarith [Real.pi_pos]
    have hle : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    have h1 := Real.strictAntiOn_cos ⟨hpos, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], hle⟩ hlt
    rw [Real.cos_pi_div_three] at h1
    exact h1
  have hquad : 4 * x ^ 2 - 2 * x - 1 = 0 := by
    rcases mul_eq_zero.mp hpoly with h | h
    · linarith
    · exact h
  have hsq : (4 * x - 1) ^ 2 = 5 := by linarith
  have hpos4 : 0 ≤ 4 * x - 1 := by linarith
  have hrt : 4 * x - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq hpos4, hsq]
  linarith

private lemma c5_sq : (2 * Real.cos (Real.pi / 5)) ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [c5_val]
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private lemma c10_sq : (2 * Real.cos (Real.pi / 10)) ^ 2 = (5 + Real.sqrt 5) / 2 := by
  have h2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
  have hc := Real.cos_two_mul (Real.pi / 10)
  rw [← h2] at hc
  have h5 := c5_val
  linarith

private lemma c_pos (n : ℕ) (hn : 4 ≤ n) : 0 < 2 * Real.cos (Real.pi / n) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hc : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo ⟨by
    linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < n), Real.pi_pos], by
    apply (div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hn')]⟩
  linarith

private lemma prod_factor (M : Multiset ℕ)
    (hM : ∀ n ∈ M, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10) :
    prod M =
      (2 * Real.cos (Real.pi / 4)) ^ (M.count 4) *
      (2 * Real.cos (Real.pi / 5)) ^ (M.count 5) *
      (2 * Real.cos (Real.pi / 6)) ^ (M.count 6) *
      (2 * Real.cos (Real.pi / 10)) ^ (M.count 10) := by
  induction M using Multiset.induction_on with
  | empty => simp [prod]
  | cons a s ih =>
    have ha := hM a (by simp)
    have hs : ∀ n ∈ s, n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 := fun n hn => hM n (by simp [hn])
    rw [show prod (a ::ₘ s) = (2 * Real.cos (Real.pi / (a : ℕ))) * prod s by simp [prod]]
    rw [ih hs]
    rcases ha with rfl | rfl | rfl | rfl
    · simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by decide : (5 : ℕ) ≠ 4),
        Multiset.count_cons_of_ne (by decide : (6 : ℕ) ≠ 4),
        Multiset.count_cons_of_ne (by decide : (10 : ℕ) ≠ 4)]
      push_cast; ring
    · simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by decide : (4 : ℕ) ≠ 5),
        Multiset.count_cons_of_ne (by decide : (6 : ℕ) ≠ 5),
        Multiset.count_cons_of_ne (by decide : (10 : ℕ) ≠ 5)]
      push_cast; ring
    · simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by decide : (4 : ℕ) ≠ 6),
        Multiset.count_cons_of_ne (by decide : (5 : ℕ) ≠ 6),
        Multiset.count_cons_of_ne (by decide : (10 : ℕ) ≠ 6)]
      push_cast; ring
    · simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne (by decide : (4 : ℕ) ≠ 10),
        Multiset.count_cons_of_ne (by decide : (5 : ℕ) ≠ 10),
        Multiset.count_cons_of_ne (by decide : (6 : ℕ) ≠ 10)]
      push_cast; ring

private lemma factor_counts_eq {a4 a6 a10 b4 b6 b10 : ℕ}
    (h : 4 ^ a4 * 9 ^ a6 * 5 ^ a10 = 4 ^ b4 * 9 ^ b6 * 5 ^ b10) :
    a4 = b4 ∧ a6 = b6 ∧ a10 = b10 := by
  have hrewrite : ∀ x y z : ℕ, 4 ^ x * 9 ^ y * 5 ^ z = 2 ^ (2 * x) * 3 ^ (2 * y) * 5 ^ z := by
    intro x y z
    have h4 : (4 : ℕ) ^ x = 2 ^ (2 * x) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h9 : (9 : ℕ) ^ y = 3 ^ (2 * y) := by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    rw [h4, h9]
  rw [hrewrite, hrewrite] at h
  have hfac (p : ℕ) (hp : p.Prime) (x y z : ℕ) :
      (2 ^ (2 * x) * 3 ^ (2 * y) * 5 ^ z).factorization p =
        (if p = 2 then 2 * x else 0) + (if p = 3 then 2 * y else 0) + (if p = 5 then z else 0) := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
          (pow_ne_zero _ (by norm_num)),
        Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))]
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hp2 : (2 : ℕ).Prime := by decide
    have hp3 : (3 : ℕ).Prime := by decide
    have hp5 : (5 : ℕ).Prime := by decide
    rw [hp2.factorization, hp3.factorization, hp5.factorization]
    simp [Finsupp.single_apply, eq_comm]
  have h2 := congrArg (fun m : ℕ => m.factorization 2) h
  have h3 := congrArg (fun m : ℕ => m.factorization 3) h
  have h5 := congrArg (fun m : ℕ => m.factorization 5) h
  rw [hfac 2 (by decide), hfac 2 (by decide)] at h2
  rw [hfac 3 (by decide), hfac 3 (by decide)] at h3
  rw [hfac 5 (by decide), hfac 5 (by decide)] at h5
  simp at h2 h3 h5
  omega

theorem h3_proof : OMA.R_mo_253899_R1.H3 := by
  intro M N hM hN hprod
  have hsq : prod M ^ 2 = prod N ^ 2 := by rw [hprod]
  rw [prod_factor M hM, prod_factor N hN] at hsq
  have hpow2 : ∀ (u v w t : ℝ) (a b c d : ℕ),
      (u ^ a * v ^ b * w ^ c * t ^ d) ^ 2 = (u ^ 2) ^ a * (v ^ 2) ^ b * (w ^ 2) ^ c * (t ^ 2) ^ d := by
    intro u v w t a b c d
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  rw [hpow2, hpow2, c4_sq, c5_sq, c6_sq, c10_sq] at hsq
  let e4 : Q5 := ⟨2, 0⟩
  let e5 : Q5 := ⟨3 / 2, 1 / 2⟩
  let e6 : Q5 := ⟨3, 0⟩
  let e10 : Q5 := ⟨5 / 2, 1 / 2⟩
  let zM : Q5 := Q5.mul (Q5.mul (Q5.mul (Q5.pow e4 (M.count 4)) (Q5.pow e5 (M.count 5)))
    (Q5.pow e6 (M.count 6))) (Q5.pow e10 (M.count 10))
  let zN : Q5 := Q5.mul (Q5.mul (Q5.mul (Q5.pow e4 (N.count 4)) (Q5.pow e5 (N.count 5)))
    (Q5.pow e6 (N.count 6))) (Q5.pow e10 (N.count 10))
  have heval_eq : zM.eval = zN.eval := by
    have he4 : e4.eval = 2 := by simp [e4, Q5.eval]
    have he5 : e5.eval = (3 + Real.sqrt 5) / 2 := by simp [e5, Q5.eval]; ring
    have he6 : e6.eval = 3 := by simp [e6, Q5.eval]
    have he10 : e10.eval = (5 + Real.sqrt 5) / 2 := by simp [e10, Q5.eval]; ring
    simpa [zM, zN, Q5.eval_mul, Q5.eval_pow, he4, he5, he6, he10] using hsq
  have hz : zM = zN := Q5.eval_injective heval_eq
  have hnorm := congrArg Q5.norm hz
  have hn4 : e4.norm = 4 := by norm_num [e4, Q5.norm]
  have hn5 : e5.norm = 1 := by norm_num [e5, Q5.norm]
  have hn6 : e6.norm = 9 := by norm_num [e6, Q5.norm]
  have hn10 : e10.norm = 5 := by norm_num [e10, Q5.norm]
  simp only [zM, zN, Q5.norm_mul, Q5.norm_pow, hn4, hn5, hn6, hn10, one_pow, mul_one] at hnorm
  have hnat : 4 ^ (M.count 4) * 9 ^ (M.count 6) * 5 ^ (M.count 10) =
      4 ^ (N.count 4) * 9 ^ (N.count 6) * 5 ^ (N.count 10) := by
    exact_mod_cast hnorm
  obtain ⟨hc4, hc6, hc10⟩ := factor_counts_eq hnat
  have hprod' := hprod
  rw [prod_factor M hM, prod_factor N hN, hc4, hc6, hc10] at hprod'
  have hp4 : 0 < (2 * Real.cos (Real.pi / 4)) ^ (N.count 4) := pow_pos (c_pos 4 (by norm_num)) _
  have hp6 : 0 < (2 * Real.cos (Real.pi / 6)) ^ (N.count 6) := pow_pos (c_pos 6 (by norm_num)) _
  have hp10 : 0 < (2 * Real.cos (Real.pi / 10)) ^ (N.count 10) := pow_pos (c_pos 10 (by norm_num)) _
  have hc5_eq : (2 * Real.cos (Real.pi / 5)) ^ (M.count 5) =
      (2 * Real.cos (Real.pi / 5)) ^ (N.count 5) := by
    have hmul : ((2 * Real.cos (Real.pi / 4)) ^ (N.count 4) *
        (2 * Real.cos (Real.pi / 6)) ^ (N.count 6) *
        (2 * Real.cos (Real.pi / 10)) ^ (N.count 10)) *
        (2 * Real.cos (Real.pi / 5)) ^ (M.count 5) =
      ((2 * Real.cos (Real.pi / 4)) ^ (N.count 4) *
        (2 * Real.cos (Real.pi / 6)) ^ (N.count 6) *
        (2 * Real.cos (Real.pi / 10)) ^ (N.count 10)) *
        (2 * Real.cos (Real.pi / 5)) ^ (N.count 5) := by linarith
    exact mul_left_cancel₀ (mul_pos (mul_pos hp4 hp6) hp10).ne' hmul
  have hc5_gt1 : 1 < 2 * Real.cos (Real.pi / 5) := by
    rw [c5_val]
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc5 : M.count 5 = N.count 5 :=
    (StrictMono.injective (pow_right_strictMono₀ hc5_gt1)) hc5_eq
  apply Multiset.ext.mpr
  intro k
  by_cases hk4 : k = 4
  · rw [hk4]; exact hc4
  by_cases hk5 : k = 5
  · rw [hk5]; exact hc5
  by_cases hk6 : k = 6
  · rw [hk6]; exact hc6
  by_cases hk10 : k = 10
  · rw [hk10]; exact hc10
  have hnotM : k ∉ M := by
    intro hmem
    rcases hM k hmem with rfl | rfl | rfl | rfl <;> contradiction
  have hnotN : k ∉ N := by
    intro hmem
    rcases hN k hmem with rfl | rfl | rfl | rfl <;> contradiction
  rw [Multiset.count_eq_zero.mpr hnotM, Multiset.count_eq_zero.mpr hnotN]

end OMA.P_mo_253899_R1_H3

theorem OMA.solution : OMA.R_mo_253899_R1.H3 := OMA.P_mo_253899_R1_H3.h3_proof
