import OMAReductions.R_mo_478719_R1
import Mathlib

/-!
With one observation on an uncountable domain the best guarantee is zero. The empty
prediction guarantees zero. For any strategy g, the sets of points x with at most k
predicted values after observing x cover the domain, so one of them is infinite when the
domain is uncountable. The uniform law on N points of that set gives success probability
at most k / N, which tends to zero.
-/

namespace OMA.P_mo_478719_R1_H1

open scoped Cardinal
open Classical OMA.S_mo_478719

theorem single (X : Type) (hX : Cardinal.mk ℕ < Cardinal.mk X) :
    IsGreatest (guarantees X 1) 0 := by
  constructor
  · refine ⟨fun _ => ∅, fun s w _ _ => ?_⟩
    simp [win]
  · rintro p ⟨g, hg⟩
    have hinf : ∃ k : ℕ, {x : X | (g [x]).card ≤ k}.Infinite := by
      by_contra h
      have hfin : ∀ k : ℕ, {x : X | (g [x]).card ≤ k}.Finite := fun k => by
        by_contra hc
        exact h ⟨k, hc⟩
      have hcount : (Set.univ : Set X).Countable := by
        have hU : (Set.univ : Set X) = ⋃ k : ℕ, {x : X | (g [x]).card ≤ k} := by
          ext x
          simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
          exact ⟨_, le_rfl⟩
        rw [hU]
        exact Set.countable_iUnion fun k => (hfin k).countable
      have hc : Countable X := Set.countable_univ_iff.mp hcount
      rw [Cardinal.mk_nat] at hX
      exact absurd (Cardinal.mk_le_aleph0_iff.mpr hc) (not_le.mpr hX)
    obtain ⟨k, hk⟩ := hinf
    by_contra hp
    push Not at hp
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / p)
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hp.le) hN
    obtain ⟨T, hTsub, hTcard⟩ := hk.exists_subset_card_eq N
    let w : X → ℝ := fun _ => 1 / (N : ℝ)
    have hsum : ∑ x ∈ T, w x = 1 := by
      simp only [w, Finset.sum_const, hTcard, nsmul_eq_mul]
      field_simp
    have hle := hg T w (fun _ _ => by positivity) hsum
    have hinner : ∀ x ∈ T, (∑ y ∈ T, if y ∈ g [x] then w y else 0) ≤ (k : ℝ) / N := by
      intro x hx
      rw [← Finset.sum_filter]
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      have hcard : (T.filter fun y => y ∈ g [x]).card ≤ k :=
        (Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2)).trans (hTsub hx)
      rw [div_eq_mul_one_div (k : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hwin : win T w g 1 [] ≤ (k : ℝ) / N := by
      simp only [win]
      calc ∑ x ∈ T, w x * (∑ y ∈ T, if y ∈ g [x] then w y else 0)
          ≤ ∑ x ∈ T, w x * ((k : ℝ) / N) :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (hinner x hx) (by positivity)
        _ = (k : ℝ) / N := by rw [← Finset.sum_mul, hsum, one_mul]
    have hkN : (k : ℝ) / N < p := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hp] at hN
      linarith
    linarith

end OMA.P_mo_478719_R1_H1

theorem OMA.solution : OMA.R_mo_478719_R1.H1 :=
  OMA.P_mo_478719_R1_H1.single
