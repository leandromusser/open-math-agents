import OMAReductions.R_Erdos78_erdos_78_R2_H2_R1
import Mathlib

/-!
Let `L = log n`, `k = ⌈c L⌉` and `M = ⌈C L⌉ / 2` with `C = 4 (R + 1) c`, where
`R = exp ((d + 1) / c)`. Once `c L ≥ 1`, the ceilings give `(R + 1) k ≤ M + 1`, so
`(M + 1 - k) / k ≥ R`. With `Nat.pow_le_choose` and `k! ≤ k ^ k`,

`C(M, k) ≥ (M + 1 - k) ^ k / k! ≥ ((M + 1 - k) / k) ^ k ≥ R ^ k = exp ((d + 1) k / c)`,

and `exp ((d + 1) k / c) ≥ exp ((d + 1) L) > exp (d L) = n ^ d`.
-/

open Filter Real in
theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2_H2_R1.H2 := by
  intro c hc d
  set R : ℝ := Real.exp ((d + 1) / c) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  refine ⟨4 * (R + 1) * c, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp (1 / c)⌉₊ + 2, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hexp : Real.exp (1 / c) ≤ n := by
    have h1 := Nat.le_ceil (Real.exp (1 / c))
    have h2 : ((⌈Real.exp (1 / c)⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show ⌈Real.exp (1 / c)⌉₊ ≤ n by omega)
    linarith
  set L := Real.log n with hLdef
  have hL : 1 / c ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hn0]; exact hexp
  have hcL : 1 ≤ c * L := by
    have := mul_le_mul_of_nonneg_left hL hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hLpos : 0 < L := by
    have : 0 < 1 / c := by positivity
    linarith
  set k := ⌈c * L⌉₊ with hkdef
  set M := ⌈4 * (R + 1) * c * L⌉₊ / 2 with hMdef
  have hk1 : c * L ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < c * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hM : 4 * (R + 1) * c * L ≤ 2 * (M : ℝ) + 1 := by
    have h1 := Nat.le_ceil (4 * (R + 1) * c * L)
    have h2 : ⌈4 * (R + 1) * c * L⌉₊ ≤ 2 * M + 1 := by
      rw [hMdef]; omega
    have h3 : ((⌈4 * (R + 1) * c * L⌉₊ : ℕ) : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hRk : (R + 1) * k ≤ (M : ℝ) + 1 := by
    have h1 : (R + 1) * k ≤ (R + 1) * (c * L + 1) :=
      mul_le_mul_of_nonneg_left hk2.le (by linarith)
    have h2 : (R + 1) * 1 ≤ (R + 1) * (c * L) := mul_le_mul_of_nonneg_left hcL (by linarith)
    have e1 : (R + 1) * (c * L + 1) = (R + 1) * (c * L) + (R + 1) := by ring
    have e2 : 4 * (R + 1) * c * L = 4 * ((R + 1) * (c * L)) := by ring
    linarith
  have hRk' : R * k + k ≤ (M : ℝ) + 1 := by
    have e : (R + 1) * k = R * k + k := by ring
    linarith
  have hkM : k ≤ M + 1 := by
    have h1 : (k : ℝ) ≤ R * k := by
      have := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have : (k : ℝ) ≤ M + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast this
  have hsub : (((M + 1 - k : ℕ)) : ℝ) = M + 1 - k := by
    rw [Nat.cast_sub hkM]; push_cast; ring
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hratio : R ≤ (((M + 1 - k : ℕ)) : ℝ) / k := by
    rw [hsub, le_div_iff₀ hkR]
    linarith
  have hchoose := Nat.pow_le_choose (α := ℝ) k M
  have hfact : ((Nat.factorial k : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hA : R ^ k ≤ ((((M + 1 - k : ℕ)) : ℝ) / k) ^ k :=
    pow_le_pow_left₀ (by positivity) hratio k
  have hB : ((((M + 1 - k : ℕ)) : ℝ) / k) ^ k ≤
      (((M + 1 - k : ℕ)) : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos k) hfact
  have hC : (n : ℝ) ^ d < R ^ k := by
    rw [hR, ← Real.exp_nat_mul]
    have e : (n : ℝ) ^ d = Real.exp (d * L) := by
      rw [hLdef, Real.exp_nat_mul, Real.exp_log hn0]
    rw [e, Real.exp_lt_exp]
    have h1 : L ≤ k / c := by rw [le_div_iff₀ hc, mul_comm]; exact hk1
    have h2 : ((d : ℝ) + 1) * L ≤ ((d : ℝ) + 1) * (k / c) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ((d : ℝ) + 1) * (k / c) = (k : ℝ) * (((d : ℝ) + 1) / c) := by ring
    have h4 : ((d : ℝ) + 1) * L = d * L + L := by ring
    linarith
  have hfinal : (n : ℝ) ^ d < (M.choose k : ℝ) := by
    calc (n : ℝ) ^ d < R ^ k := hC
      _ ≤ _ := hA
      _ ≤ _ := hB
      _ ≤ _ := hchoose
  exact_mod_cast hfinal
