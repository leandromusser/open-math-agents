import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import Mathlib

/-!
# Vertex-injective parametrization of a disjoint oriented edge packing

Enumerating `M` via `M.equivFin.symm` produces endpoints `u, v : Fin M.card → V` such that
`(u j, v j) ∈ M` for all `j`. Distinctness of endpoints within each edge and pairwise
disjointness of distinct edges imply that `(b, j) ↦ if b then u j else v j` is injective.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdisj
  let e : Fin M.card ≃ {x // x ∈ M} := M.equivFin.symm
  let u : Fin M.card → V := fun j => (e j).1.1
  let v : Fin M.card → V := fun j => (e j).1.2
  refine ⟨u, v, ?_, fun j => (e j).2⟩
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ hEq
  dsimp only at hEq
  by_cases hj : j₁ = j₂
  · subst hj
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; exact hne (e j₁).1 (e j₁).2 hEq.symm
    · exfalso; exact hne (e j₁).1 (e j₁).2 hEq
    · rfl
  · exfalso
    have hene : (e j₁).1 ≠ (e j₂).1 := fun h => hj (e.injective (Subtype.ext h))
    have hd := Set.disjoint_left.mp (hdisj (e j₁).1 (e j₁).2 (e j₂).1 (e j₂).2 hene)
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    · exact hd (show v j₁ ∈ ({(e j₁).1.1, (e j₁).1.2} : Set V) from Or.inr rfl)
        (hEq ▸ show v j₂ ∈ ({(e j₂).1.1, (e j₂).1.2} : Set V) from Or.inr rfl)
    · exact hd (show v j₁ ∈ ({(e j₁).1.1, (e j₁).1.2} : Set V) from Or.inr rfl)
        (hEq ▸ show u j₂ ∈ ({(e j₂).1.1, (e j₂).1.2} : Set V) from Or.inl rfl)
    · exact hd (show u j₁ ∈ ({(e j₁).1.1, (e j₁).1.2} : Set V) from Or.inl rfl)
        (hEq ▸ show v j₂ ∈ ({(e j₂).1.1, (e j₂).1.2} : Set V) from Or.inr rfl)
    · exact hd (show u j₁ ∈ ({(e j₁).1.1, (e j₁).1.2} : Set V) from Or.inl rfl)
        (hEq ▸ show u j₂ ∈ ({(e j₂).1.1, (e j₂).1.2} : Set V) from Or.inl rfl)
