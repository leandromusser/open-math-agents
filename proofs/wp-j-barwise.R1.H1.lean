import OMAReductions.R_wp_j_barwise_R1
import Mathlib

/-!
A structural recursion F on codes returns, for n = φ.code, the lists of free element and
free set variables of φ (as some (l₁, l₂)), and returns none on every number that is not a
code. Each step of F only reads the tag n.unpair.1 and the values of F at the smaller
numbers n.unpair.2, n.unpair.2.unpair.1 and n.unpair.2.unpair.2, so F is primitive
recursive by Primrec.nat_strong_rec. A number codes a sentence exactly when
F n = some ([], []), which is a primitive recursive, hence computable, predicate.
-/

namespace OMA.P_wp_j_barwise_R1_H1
open OMA.S_wp_j_barwise

abbrev Sg := Option (List ℕ × List ℕ)

def stepF (n : ℕ) (look : ℕ → Sg) : Sg :=
  if n.unpair.1 = 0 then some ([n.unpair.2.unpair.1, n.unpair.2.unpair.2], [])
  else if n.unpair.1 = 1 then some ([n.unpair.2.unpair.1, n.unpair.2.unpair.2], [])
  else if n.unpair.1 = 2 then some ([n.unpair.2.unpair.1], [n.unpair.2.unpair.2])
  else if n.unpair.1 = 3 then look n.unpair.2
  else if n.unpair.1 = 4 then
    (look n.unpair.2.unpair.1).bind
      (fun a => (look n.unpair.2.unpair.2).map (fun b => (a.1 ++ b.1, a.2 ++ b.2)))
  else if n.unpair.1 = 5 then
    (look n.unpair.2.unpair.2).map (fun a => (a.1.filter (fun y => y ≠ n.unpair.2.unpair.1), a.2))
  else if n.unpair.1 = 6 then
    (look n.unpair.2.unpair.2).map (fun a => (a.1, a.2.filter (fun y => y ≠ n.unpair.2.unpair.1)))
  else none

def F (n : ℕ) : Sg := stepF n (fun i => if h : i < n then F i else none)
decreasing_by exact h

def step (L : List Sg) : Sg := stepF L.length (fun i => (L[i]?).getD none)

lemma lt_pair_right {t r : ℕ} (ht : 1 ≤ t) : r < Nat.pair t r := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

lemma F_code : ∀ φ : Formula, ∃ l1 l2 : List ℕ, F φ.code = some (l1, l2) ∧
    l1.toFinset = φ.freeElem ∧ l2.toFinset = φ.freeSet := by
  intro φ
  induction φ with
  | lt x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [Formula.code, F]; simp [stepF]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | eq x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [Formula.code, F]; simp [stepF]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | mem x X =>
    refine ⟨[x], [X], ?_, ?_, ?_⟩
    · rw [Formula.code, F]; simp [stepF]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | neg φ ih =>
    obtain ⟨l1, l2, h, h1, h2⟩ := ih
    refine ⟨l1, l2, ?_, by simpa [Formula.freeElem] using h1, by simpa [Formula.freeSet] using h2⟩
    have hlt : φ.code < Nat.pair 3 φ.code := lt_pair_right (by norm_num)
    rw [Formula.code, F]
    simp [stepF, hlt, h]
  | conj φ ψ ih1 ih2 =>
    obtain ⟨l1, l2, h, h1, h2⟩ := ih1
    obtain ⟨m1, m2, h', h1', h2'⟩ := ih2
    refine ⟨l1 ++ m1, l2 ++ m2, ?_, ?_, ?_⟩
    · have hlt : Nat.pair φ.code ψ.code < Nat.pair 4 (Nat.pair φ.code ψ.code) :=
        lt_pair_right (by norm_num)
      have hlt1 : φ.code < Nat.pair 4 (Nat.pair φ.code ψ.code) :=
        lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
      have hlt2 : ψ.code < Nat.pair 4 (Nat.pair φ.code ψ.code) :=
        lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
      rw [Formula.code, F]
      simp [stepF, hlt1, hlt2, h, h']
    · simp [Formula.freeElem, List.toFinset_append, h1, h1']
    · simp [Formula.freeSet, List.toFinset_append, h2, h2']
  | exElem x φ ih =>
    obtain ⟨l1, l2, h, h1, h2⟩ := ih
    refine ⟨l1.filter (fun y => y ≠ x), l2, ?_, ?_, by simpa [Formula.freeSet] using h2⟩
    · have hlt : Nat.pair x φ.code < Nat.pair 5 (Nat.pair x φ.code) :=
        lt_pair_right (by norm_num)
      have hlt2 : φ.code < Nat.pair 5 (Nat.pair x φ.code) :=
        lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
      rw [Formula.code, F]
      simp [stepF, hlt2, h]
    · rw [List.toFinset_filter, h1]
      ext y
      simp [Formula.freeElem, and_comm]
  | exSet X φ ih =>
    obtain ⟨l1, l2, h, h1, h2⟩ := ih
    refine ⟨l1, l2.filter (fun y => y ≠ X), ?_, by simpa [Formula.freeElem] using h1, ?_⟩
    · have hlt : Nat.pair X φ.code < Nat.pair 6 (Nat.pair X φ.code) :=
        lt_pair_right (by norm_num)
      have hlt2 : φ.code < Nat.pair 6 (Nat.pair X φ.code) :=
        lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
      rw [Formula.code, F]
      simp [stepF, hlt2, h]
    · rw [List.toFinset_filter, h2]
      ext y
      simp [Formula.freeSet, and_comm]

lemma F_inv : ∀ n : ℕ, ∀ v, F n = some v → ∃ φ : Formula, φ.code = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv
  rw [F] at hv
  obtain ⟨t, r, rfl⟩ : ∃ t r, n = Nat.pair t r := ⟨n.unpair.1, n.unpair.2, (Nat.pair_unpair n).symm⟩
  have hr1 : r.unpair.1 ≤ r := Nat.unpair_left_le r
  have hr2 : r.unpair.2 ≤ r := Nat.unpair_right_le r
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ 7 ≤ t by omega) with
    h | h | h | h | h | h | h | h
  · subst h; exact ⟨.lt r.unpair.1 r.unpair.2, by simp [Formula.code]⟩
  · subst h; exact ⟨.eq r.unpair.1 r.unpair.2, by simp [Formula.code]⟩
  · subst h; exact ⟨.mem r.unpair.1 r.unpair.2, by simp [Formula.code]⟩
  · subst h
    have hlt : r < Nat.pair 3 r := lt_pair_right (by norm_num)
    simp [stepF, hlt] at hv
    obtain ⟨φ, hφ⟩ := ih r hlt v hv
    exact ⟨.neg φ, by simp [Formula.code, hφ]⟩
  · subst h
    have hlt : r < Nat.pair 4 r := lt_pair_right (by norm_num)
    have hlt1 : r.unpair.1 < Nat.pair 4 r := by omega
    have hlt2 : r.unpair.2 < Nat.pair 4 r := by omega
    rcases h1 : F r.unpair.1 with _ | a
    · simp [stepF, hlt1, hlt2, h1] at hv
    · obtain ⟨φ, hφ⟩ := ih _ hlt1 _ h1
      rcases h2 : F r.unpair.2 with _ | b
      · simp [stepF, hlt1, hlt2, h1, h2] at hv
      · obtain ⟨ψ, hψ⟩ := ih _ hlt2 _ h2
        exact ⟨.conj φ ψ, by simp [Formula.code, hφ, hψ]⟩
  · subst h
    have hlt : r < Nat.pair 5 r := lt_pair_right (by norm_num)
    have hlt2 : r.unpair.2 < Nat.pair 5 r := by omega
    rcases h1 : F r.unpair.2 with _ | a
    · simp [stepF, hlt2, h1] at hv
    obtain ⟨φ, hφ⟩ := ih _ hlt2 _ h1
    exact ⟨.exElem r.unpair.1 φ, by simp [Formula.code, hφ]⟩
  · subst h
    have hlt : r < Nat.pair 6 r := lt_pair_right (by norm_num)
    have hlt2 : r.unpair.2 < Nat.pair 6 r := by omega
    rcases h1 : F r.unpair.2 with _ | a
    · simp [stepF, hlt2, h1] at hv
    obtain ⟨φ, hφ⟩ := ih _ hlt2 _ h1
    exact ⟨.exSet r.unpair.1 φ, by simp [Formula.code, hφ]⟩
  · simp [stepF, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega,
      show t ≠ 3 by omega, show t ≠ 4 by omega, show t ≠ 5 by omega, show t ≠ 6 by omega] at hv

lemma step_primrec : Primrec step := by
  have hn : Primrec (fun L : List Sg => L.length) := Primrec.list_length
  have ht : Primrec (fun L : List Sg => L.length.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp hn)
  have hr : Primrec (fun L : List Sg => L.length.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp hn)
  have hr1 : Primrec (fun L : List Sg => L.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hr)
  have hr2 : Primrec (fun L : List Sg => L.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hr)
  have hlook : ∀ {e : List Sg → ℕ}, Primrec e → Primrec (fun L : List Sg => (L[e L]?).getD none) :=
    fun he => Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id he) (Primrec.const none)
  have hc : ∀ k : ℕ, PrimrecPred (fun L : List Sg => L.length.unpair.1 = k) :=
    fun k => Primrec.eq.comp ht (Primrec.const k)
  have b0 : Primrec (fun L : List Sg =>
      (some ([L.length.unpair.2.unpair.1, L.length.unpair.2.unpair.2], []) : Sg)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.list_cons.comp hr1
      (Primrec.list_cons.comp hr2 (Primrec.const []))) (Primrec.const []))
  have b2 : Primrec (fun L : List Sg =>
      (some ([L.length.unpair.2.unpair.1], [L.length.unpair.2.unpair.2]) : Sg)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.list_cons.comp hr1 (Primrec.const []))
      (Primrec.list_cons.comp hr2 (Primrec.const [])))
  have hne : PrimrecRel (fun a b : ℕ => a ≠ b) := Primrec.eq.not
  have b4 : Primrec (fun L : List Sg => ((L[L.length.unpair.2.unpair.1]?).getD none).bind
      (fun a => ((L[L.length.unpair.2.unpair.2]?).getD none).map
        (fun b => (a.1 ++ b.1, a.2 ++ b.2)))) := by
    refine Primrec.option_bind (hlook hr1) ?_
    refine Primrec.option_map ((hlook hr2).comp Primrec.fst) ?_
    exact (Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  have b5 : Primrec (fun L : List Sg => ((L[L.length.unpair.2.unpair.2]?).getD none).map
      (fun a => (a.1.filter (fun y => y ≠ L.length.unpair.2.unpair.1), a.2))) := by
    refine Primrec.option_map (hlook hr2) ?_
    exact (Primrec.pair (hne.listFilter.comp (Primrec.fst.comp Primrec.snd) (hr1.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂
  have b6 : Primrec (fun L : List Sg => ((L[L.length.unpair.2.unpair.2]?).getD none).map
      (fun a => (a.1, a.2.filter (fun y => y ≠ L.length.unpair.2.unpair.1)))) := by
    refine Primrec.option_map (hlook hr2) ?_
    exact (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (hne.listFilter.comp (Primrec.snd.comp Primrec.snd) (hr1.comp Primrec.fst))).to₂
  exact (Primrec.ite (hc 0) b0 (Primrec.ite (hc 1) b0 (Primrec.ite (hc 2) b2
    (Primrec.ite (hc 3) (hlook hr) (Primrec.ite (hc 4) b4 (Primrec.ite (hc 5) b5
    (Primrec.ite (hc 6) b6 (Primrec.const none)))))))).of_eq fun L => rfl

lemma F_primrec : Primrec F := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => F n) :=
    Primrec.nat_strong_rec (fun _ n => F n) (g := fun _ L => some (step L))
      (Primrec.option_some.comp (step_primrec.comp Primrec.snd)).to₂ (by
        intro _ n
        simp only [Option.some.injEq]
        conv_rhs => rw [F]
        unfold step
        simp only [List.length_map, List.length_range]
        congr 1
        funext i
        by_cases h : i < n
        · simp [h]
        · rw [dif_neg h, List.getElem?_map,
            List.getElem?_eq_none_iff.mpr (by simp only [List.length_range]; omega)]
          rfl)
  exact h2.comp (Primrec.const ()) Primrec.id

theorem sol : ComputablePred (fun n : ℕ => ∃ φ : Formula, φ.code = n ∧ φ.IsSentence) := by
  have hp : PrimrecPred (fun n => F n = some ([], [])) :=
    Primrec.eq.comp F_primrec (Primrec.const _)
  refine hp.computablePred.of_eq fun n => ?_
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := F_inv n _ h
    obtain ⟨l1, l2, hF, h1, h2⟩ := F_code φ
    rw [h, Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    exact ⟨φ, rfl, by simpa using h1.symm, by simpa using h2.symm⟩
  · rintro ⟨φ, rfl, hs1, hs2⟩
    obtain ⟨l1, l2, hF, h1, h2⟩ := F_code φ
    rw [hs1, List.toFinset_eq_empty_iff] at h1
    rw [hs2, List.toFinset_eq_empty_iff] at h2
    rw [hF, h1, h2]
end OMA.P_wp_j_barwise_R1_H1

theorem OMA.solution : OMA.R_wp_j_barwise_R1.H1 := OMA.P_wp_j_barwise_R1_H1.sol
