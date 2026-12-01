import OMAReductions.R_Erdos396_erdos_396_R25
import Mathlib

/-!
Exact factorial-product identities (`n.descFactorial m * (n - m)! = n!` and
`n.centralBinom * n! * n! = (2 * n)!`), the cubic factorial divisibility equivalence
`n.descFactorial (k + 1) ∣ n.centralBinom ↔ (n!)^3 ∣ (2 * n)! * (n - (k + 1))!`,
and the corresponding `p`-adic valuation equivalence.
-/

namespace OMA.P_Erdos396_R25_H1

private lemma desc_mul_fact {n m : ℕ} (hmn : m ≤ n) :
    n.descFactorial m * (n - m).factorial = n.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < n - m := by omega
    have hfac : (n - m) * (n - (m + 1)).factorial = (n - m).factorial := by
      rw [show n - (m + 1) = (n - m) - 1 by omega]
      exact Nat.mul_factorial_pred hpos.ne'
    calc n.descFactorial (m + 1) * (n - (m + 1)).factorial
        = (n - m) * n.descFactorial m * (n - (m + 1)).factorial := by
          rw [Nat.descFactorial_succ]
      _ = n.descFactorial m * ((n - m) * (n - (m + 1)).factorial) := by ring
      _ = n.descFactorial m * (n - m).factorial := by rw [hfac]
      _ = n.factorial := ih (by omega)

private lemma central_mul_fact (n : ℕ) :
    n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  simpa [Nat.centralBinom, mul_assoc] using h

private lemma desc_pos {n k : ℕ} (hkn : k < n) : 0 < n.descFactorial (k + 1) := by
  have h := desc_mul_fact (show k + 1 ≤ n by omega)
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  by_contra! h0
  have hz : n.descFactorial (k + 1) = 0 := by omega
  rw [hz, zero_mul] at h
  omega

private lemma dvd_iff_cubic {k n : ℕ} (hkn : k < n) :
    n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.factorial) ^ 3 ∣ (2 * n).factorial * (n - (k + 1)).factorial := by
  have hdesc := desc_mul_fact (show k + 1 ≤ n by omega)
  have hcent := central_mul_fact n
  have hpos : 0 < n.factorial * n.factorial * (n - (k + 1)).factorial := by positivity
  have hmul :
      n.descFactorial (k + 1) * (n.factorial * n.factorial * (n - (k + 1)).factorial) =
        (n.factorial) ^ 3 := by
    calc n.descFactorial (k + 1) * (n.factorial * n.factorial * (n - (k + 1)).factorial)
        = (n.descFactorial (k + 1) * (n - (k + 1)).factorial) * (n.factorial * n.factorial) := by
          ring
      _ = n.factorial * (n.factorial * n.factorial) := by rw [hdesc]
      _ = (n.factorial) ^ 3 := by ring
  have hmul2 :
      n.centralBinom * (n.factorial * n.factorial * (n - (k + 1)).factorial) =
        (2 * n).factorial * (n - (k + 1)).factorial := by
    calc n.centralBinom * (n.factorial * n.factorial * (n - (k + 1)).factorial)
        = (n.centralBinom * n.factorial * n.factorial) * (n - (k + 1)).factorial := by ring
      _ = (2 * n).factorial * (n - (k + 1)).factorial := by rw [hcent]
  rw [← hmul, ← hmul2]
  exact (mul_dvd_mul_iff_right hpos.ne').symm

private lemma val_iff_cubic {k n : ℕ} (hkn : k < n) (p : ℕ) :
    (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      3 * (n.factorial).factorization p ≤
        ((2 * n).factorial).factorization p + ((n - (k + 1)).factorial).factorization p := by
  have hdesc := desc_mul_fact (show k + 1 ≤ n by omega)
  have hcent := central_mul_fact n
  have hdne : n.descFactorial (k + 1) ≠ 0 := (desc_pos hkn).ne'
  have hcne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsne : (n - (k + 1)).factorial ≠ 0 := Nat.factorial_ne_zero _
  have h1 :
      (n.descFactorial (k + 1)).factorization p + ((n - (k + 1)).factorial).factorization p =
        (n.factorial).factorization p := by
    have := congrArg (fun x : ℕ => x.factorization p) hdesc
    rw [Nat.factorization_mul hdne hsne, Finsupp.add_apply] at this
    exact this
  have h2 :
      (n.centralBinom).factorization p + 2 * (n.factorial).factorization p =
        ((2 * n).factorial).factorization p := by
    have := congrArg (fun x : ℕ => x.factorization p) hcent
    rw [Nat.factorization_mul (mul_ne_zero hcne hfne) hfne,
      Nat.factorization_mul hcne hfne] at this
    simp only [Finsupp.add_apply] at this
    omega
  omega

end OMA.P_Erdos396_R25_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 :=
  ⟨fun _ _ hmn => OMA.P_Erdos396_R25_H1.desc_mul_fact hmn,
   fun n => OMA.P_Erdos396_R25_H1.central_mul_fact n,
   fun _ _ hkn => ⟨OMA.P_Erdos396_R25_H1.dvd_iff_cubic hkn,
     fun p => OMA.P_Erdos396_R25_H1.val_iff_cubic hkn p⟩⟩
