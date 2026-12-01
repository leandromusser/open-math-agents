import OMAReductions.R_oeis_a267230_R1
import Mathlib

/-!
Generating function for OEIS A267230, proved by partitioning good length-`n` arrays over
`Fin 7` to establish the closed form for `a n` (`n > 1`) together with `a 1 = 7`, and then
verifying the degree-7 linear recurrence coefficient by coefficient in `PowerSeries ℚ`.
-/

namespace OMA.P_oeis_a267230_R1_H1

open OMA.S_oeis_a267230 Finset PowerSeries
open scoped Classical

private def NoAdj {n : ℕ} (x : Fin n → Fin 7) : Prop :=
  ∀ i j : Fin n, i.val + 1 = j.val → x i ≠ x j

private noncomputable def NoAdjEnd (m : ℕ) (v : Fin 7) : Finset (Fin (m + 1) → Fin 7) :=
  Finset.univ.filter (fun x => NoAdj x ∧ x (Fin.last m) = v)

private lemma card_noAdjEnd (m : ℕ) (v : Fin 7) : (NoAdjEnd m v).card = 6 ^ m := by
  induction m generalizing v with
  | zero =>
    have h : NoAdjEnd 0 v = {fun _ => v} := by
      ext x
      simp only [NoAdjEnd, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        funext i
        have hi : i = Fin.last 0 := Fin.ext (by omega)
        rw [hi, hx]
      · rintro rfl
        refine ⟨fun i j hij => ?_, rfl⟩
        have := i.isLt
        have := j.isLt
        omega
    rw [h, card_singleton, pow_zero]
  | succ m ih =>
    have hbij : (NoAdjEnd (m + 1) v).card =
        ((Finset.univ.erase v).biUnion (fun w => (NoAdjEnd m w).image (fun y => Fin.snoc (α := fun _ => Fin 7) y v))).card := by
      congr 1
      ext x
      simp only [NoAdjEnd, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, mem_image,
        and_true]
      constructor
      · rintro ⟨hnadj, hlast⟩
        refine ⟨x (Fin.last m).castSucc, ?_, fun i => x i.castSucc, ⟨?_, rfl⟩, ?_⟩
        · intro heq
          have := hnadj (Fin.last m).castSucc (Fin.last (m + 1)) (by simp)
          exact this (heq.trans hlast.symm)
        · intro i j hij
          exact hnadj i.castSucc j.castSucc (by simpa using hij)
        · funext k
          refine Fin.lastCases ?_ ?_ k
          · simp [Fin.snoc_last, hlast]
          · intro i
            simp [Fin.snoc_castSucc]
      · rintro ⟨w, hwv, y, ⟨hyna, hylast⟩, rfl⟩
        refine ⟨?_, Fin.snoc_last (α := fun _ => Fin 7) v y⟩
        intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ j
        · intro hij heq
          have hi : i = (Fin.last m).castSucc := by
            ext
            simp only [Fin.val_castSucc, Fin.val_last] at hij ⊢
            omega
          rw [hi, Fin.snoc_castSucc, Fin.snoc_last, hylast] at heq
          exact hwv heq
        · intro j' hij
          have hi_lt : i.val < m + 1 := by
            simp only [Fin.val_castSucc] at hij
            omega
          let i' : Fin (m + 1) := ⟨i.val, hi_lt⟩
          have hi_eq : i = i'.castSucc := by ext; rfl
          rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hyna i' j' (by simpa [i'] using hij)
    rw [hbij, card_biUnion]
    · have hterm : ∀ w ∈ (Finset.univ : Finset (Fin 7)).erase v,
          ((NoAdjEnd m w).image (fun y => Fin.snoc (α := fun _ => Fin 7) y v)).card = 6 ^ m := by
        intro w _
        rw [card_image_of_injective _ (fun y₁ y₂ h => by
          funext i
          have := congrFun h i.castSucc
          simpa [Fin.snoc_castSucc] using this), ih w]
      rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ v), card_univ,
        Fintype.card_fin, smul_eq_mul, pow_succ']
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y₁, hy₁, rfl⟩ := mem_image.mp hx1
      obtain ⟨y₂, hy₂, heq⟩ := mem_image.mp hx2
      have h1 : y₁ (Fin.last m) = w₁ := (mem_filter.mp hy₁).2.2
      have h2 : y₂ (Fin.last m) = w₂ := (mem_filter.mp hy₂).2.2
      have hval := congrFun heq (Fin.last m).castSucc
      simp only [Fin.snoc_castSucc, h1, h2] at hval
      exact hne hval.symm

private lemma card_noAdj (m : ℕ) :
    (Finset.univ.filter (fun x : Fin (m + 1) → Fin 7 => NoAdj x)).card = 7 * 6 ^ m := by
  classical
  have h : Finset.univ.filter (fun x : Fin (m + 1) → Fin 7 => NoAdj x) =
      (Finset.univ : Finset (Fin 7)).biUnion (fun v => NoAdjEnd m v) := by
    ext x
    simp [NoAdjEnd]
  rw [h, card_biUnion]
  · simp [card_noAdjEnd]
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_filter.mp hx1).2.2
    have h2 := (mem_filter.mp hx2).2.2
    exact hne (h1.symm.trans h2)

private def FirstRep (n : ℕ) (i : Fin (n - 1)) (v : Fin 7) : Finset (Fin n → Fin 7) :=
  Finset.univ.filter (fun x =>
    Good x ∧
    x ⟨i.val, by omega⟩ = v ∧
    x ⟨i.val + 1, by omega⟩ = v ∧
    ∀ k l : Fin n, k.val + 1 = l.val → l.val < i.val + 1 → x k ≠ x l)

private lemma card_firstRep {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) (v : Fin 7) :
    (FirstRep n i v).card = 6 ^ i.val * v.val ^ (n - 2 - i.val) := by
  classical
  let pref : (Fin n → Fin 7) → (Fin (i.val + 1) → Fin 7) :=
    fun x t => x ⟨t.val, by omega⟩
  have hsuff_lt : ∀ x ∈ FirstRep n i v, ∀ s : Fin (n - 2 - i.val),
      (x ⟨i.val + 2 + s.val, by omega⟩).val < v.val := by
    intro x hx s
    obtain ⟨_, hgood, hxi, hxi1, hmin⟩ := mem_filter.mp hx
    have hlt := hgood ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ rfl (hxi.trans hxi1.symm)
      hmin ⟨i.val + 2 + s.val, by omega⟩ (by simp only [Fin.lt_def]; omega)
    rw [hxi1] at hlt
    exact hlt
  have hcard_suff : Fintype.card (Fin (n - 2 - i.val) → Fin v.val) = v.val ^ (n - 2 - i.val) := by
    simp
  rw [← card_noAdjEnd i.val v, ← hcard_suff, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij
    (fun x hx => (pref x, fun s : Fin (n - 2 - i.val) =>
      ⟨(x ⟨i.val + 2 + s.val, by omega⟩).val, hsuff_lt x hx s⟩))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, _, hxi, _, hmin⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    show pref x ∈ NoAdjEnd i.val v
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro a b hab
      exact hmin ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by simpa using hab) (by simp; omega)
    · simpa [pref] using hxi
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, _, hxi1₁, _⟩ := (mem_filter.mp hx₁).2
    obtain ⟨_, _, hxi1₂, _⟩ := (mem_filter.mp hx₂).2
    obtain ⟨hp, hs⟩ := Prod.mk.inj heq
    funext t
    by_cases ht1 : t.val ≤ i.val
    · have := congrFun hp ⟨t.val, by omega⟩
      simpa [pref] using this
    · by_cases ht2 : t.val = i.val + 1
      · have ht_eq : t = ⟨i.val + 1, by omega⟩ := Fin.ext ht2
        rw [ht_eq, hxi1₁, hxi1₂]
      · let s : Fin (n - 2 - i.val) := ⟨t.val - (i.val + 2), by omega⟩
        have hsval := congrArg Fin.val (congrFun hs s)
        dsimp only at hsval
        have hidx : (⟨i.val + 2 + s.val, by omega⟩ : Fin n) = t := by
          ext; dsimp [s]; omega
        rw [hidx] at hsval
        exact Fin.ext hsval
  · intro ⟨p, q⟩ hpq
    obtain ⟨hp, _⟩ := mem_product.mp hpq
    have hpmem : NoAdj p ∧ p (Fin.last i.val) = v := by simpa [NoAdjEnd] using hp
    obtain ⟨hpna, hplast⟩ := hpmem
    let x : Fin n → Fin 7 := fun t =>
      if h1 : t.val ≤ i.val then p ⟨t.val, by omega⟩
      else if h2 : t.val = i.val + 1 then v
      else ⟨(q ⟨t.val - (i.val + 2), by omega⟩).val, lt_trans (q _).isLt v.isLt⟩
    have hxi : x ⟨i.val, by omega⟩ = v := by
      simp only [x, le_refl, ↓reduceDIte]
      exact hplast
    have hxi1 : x ⟨i.val + 1, by omega⟩ = v := by
      have hne : ¬ (i.val + 1 ≤ i.val) := by omega
      simp only [x, hne, ↓reduceDIte]
    have hmin : ∀ k l : Fin n, k.val + 1 = l.val → l.val < i.val + 1 → x k ≠ x l := by
      intro k l hkl hl
      have hk : k.val ≤ i.val := by omega
      have hl' : l.val ≤ i.val := by omega
      simp only [x, hk, hl', ↓reduceDIte]
      exact hpna ⟨k.val, by omega⟩ ⟨l.val, by omega⟩ (by simpa using hkl)
    have hgood : Good x := by
      intro a b hab hxeq hamin t ht
      have hbeq : b.val = i.val + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin a b hab hlt hxeq
        · exact hamin ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ rfl hgt (hxi.trans hxi1.symm)
      have hxb : x b = v := by
        have hb : b = ⟨i.val + 1, by omega⟩ := Fin.ext hbeq
        rw [hb, hxi1]
      rw [hxb]
      have ht1 : ¬ (t.val ≤ i.val) := by rw [Fin.lt_def] at ht; omega
      have ht2 : t.val ≠ i.val + 1 := by rw [Fin.lt_def] at ht; omega
      simp only [x, ht1, ht2, ↓reduceDIte, Fin.lt_def]
      exact (q ⟨t.val - (i.val + 2), by omega⟩).isLt
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, hgood, hxi, hxi1, hmin⟩, ?_⟩
    apply Prod.ext
    · funext t
      have ht : t.val ≤ i.val := by omega
      simp [pref, x, ht]
    · funext s
      have hs1 : ¬ (i.val + 2 + s.val ≤ i.val) := by omega
      have hs2 : i.val + 2 + s.val ≠ i.val + 1 := by omega
      ext
      simp only [x, hs1, hs2, ↓reduceDIte]
      congr 2
      ext
      dsimp only
      omega

private lemma a_one : a 1 = 7 := by
  classical
  have h : Finset.univ.filter (fun x : Fin 1 → Fin 7 => Good x) = Finset.univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    intro i j hij
    omega
  unfold a
  rw [h, card_univ]
  simp

private lemma a_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    a n = 7 * 6 ^ (n - 1) +
      ∑ v : Fin 7, ∑ i : Fin (n - 1), 6 ^ i.val * v.val ^ (n - 2 - i.val) := by
  classical
  have hpart :
      Finset.univ.filter (fun x : Fin n → Fin 7 => Good x) =
        Finset.univ.filter (fun x : Fin n → Fin 7 => NoAdj x) ∪
          (Finset.univ : Finset (Fin 7 × Fin (n - 1))).biUnion (fun p => FirstRep n p.2 p.1) := by
    ext x
    simp only [FirstRep, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, Prod.exists]
    constructor
    · intro hgood
      by_cases hna : NoAdj x
      · exact Or.inl hna
      · right
        unfold NoAdj at hna
        push Not at hna
        have hex : ∃ m : ℕ, ∃ hm : m + 1 < n, x ⟨m, by omega⟩ = x ⟨m + 1, hm⟩ := by
          obtain ⟨i, j, hij, heq⟩ := hna
          refine ⟨i.val, by omega, ?_⟩
          have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
          rw [← hj]
          exact heq
        let m := Nat.find hex
        have hm := Nat.find_spec hex
        obtain ⟨hmlt, hmeq⟩ := hm
        refine ⟨x ⟨m, by omega⟩, ⟨m, by omega⟩, hgood, rfl, hmeq.symm, ?_⟩
        intro k l hkl hl heqkl
        dsimp only at hl
        have hklt : k.val < m := by omega
        have hnot := Nat.find_min hex hklt
        push Not at hnot
        have hl_eq : l = ⟨k.val + 1, by omega⟩ := Fin.ext hkl.symm
        rw [hl_eq] at heqkl
        exact hnot (by omega) heqkl
    · rintro (hna | ⟨v, i, hgood, _, _, _⟩)
      · intro a b hab heq
        exact (hna a b hab heq).elim
      · exact hgood
  have hdisj_top :
      Disjoint (Finset.univ.filter (fun x : Fin n → Fin 7 => NoAdj x))
        ((Finset.univ : Finset (Fin 7 × Fin (n - 1))).biUnion (fun p => FirstRep n p.2 p.1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hna := (mem_filter.mp hx1).2
    obtain ⟨⟨v, i⟩, _, hxrep⟩ := mem_biUnion.mp hx2
    obtain ⟨_, _, hxi, hxi1, _⟩ := mem_filter.mp hxrep
    exact hna ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ rfl (hxi.trans hxi1.symm)
  have hdisj_rep :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 7 × Fin (n - 1))) : Set (Fin 7 × Fin (n - 1)))
        (fun p : Fin 7 × Fin (n - 1) => FirstRep n p.2 p.1) := by
    rintro ⟨v₁, i₁⟩ _ ⟨v₂, i₂⟩ _ hne
    change Disjoint (FirstRep n i₁ v₁) (FirstRep n i₂ v₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, hxi1, hxi1', hmin1⟩ := mem_filter.mp hx1
    obtain ⟨_, _, hxi2, hxi2', hmin2⟩ := mem_filter.mp hx2
    have hi : i₁ = i₂ := by
      apply Fin.ext
      by_contra hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact hmin2 ⟨i₁.val, by omega⟩ ⟨i₁.val + 1, by omega⟩ rfl (by simp; omega)
          (hxi1.trans hxi1'.symm)
      · exact hmin1 ⟨i₂.val, by omega⟩ ⟨i₂.val + 1, by omega⟩ rfl (by simp; omega)
          (hxi2.trans hxi2'.symm)
    subst hi
    have hv : v₁ = v₂ := hxi1.symm.trans hxi2
    subst hv
    exact hne rfl
  unfold a
  rw [hpart, card_union_of_disjoint hdisj_top, card_biUnion hdisj_rep]
  have hno : (Finset.univ.filter (fun x : Fin n → Fin 7 => NoAdj x)).card = 7 * 6 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using card_noAdj m
  rw [hno]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => card_firstRep hn i v

private lemma geom_sum_rat (v : ℚ) (m : ℕ) :
    (6 - v) * ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * v ^ (m - 1 - i) = 6 ^ m - v ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * v ^ (m - i) =
          v * ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * v ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hexp : m - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [mul_add, hshift]
    calc (6 - v) * (v * ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * v ^ (m - 1 - i)) + (6 - v) * 6 ^ m
        = v * ((6 - v) * ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * v ^ (m - 1 - i)) + (6 - v) * 6 ^ m := by
          ring
      _ = v * (6 ^ m - v ^ m) + (6 - v) * 6 ^ m := by rw [ih]
      _ = 6 ^ (m + 1) - v ^ (m + 1) := by rw [pow_succ, pow_succ]; ring

private lemma sum_six_rat (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, (6 : ℚ) ^ i * (6 : ℚ) ^ (m - 1 - i) = (m : ℚ) * (6 : ℚ) ^ (m - 1) := by
  have h : ∀ i ∈ Finset.range m, (6 : ℚ) ^ i * (6 : ℚ) ^ (m - 1 - i) = (6 : ℚ) ^ (m - 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma a_closed_form {n : ℕ} (hn : 1 < n) :
    (a n : ℚ) =
      (-45 * 2 ^ n - 40 * 3 ^ n - 45 * 4 ^ n - 72 * 5 ^ n + 557 * 6 ^ n +
        10 * 6 ^ n * n - 72) / 360 := by
  have hn2 : 2 ≤ n := by omega
  have ha := a_eq_sum hn2
  have haQ :
      (a n : ℚ) = 7 * (6 : ℚ) ^ (n - 1) +
        ∑ v : Fin 7, ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (v.val : ℚ) ^ (n - 2 - i) := by
    rw [ha]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fin.sum_univ_eq_sum_range (fun i => (6 : ℚ) ^ i * (v.val : ℚ) ^ (n - 2 - i)) (n - 1)]
  rw [haQ]
  have hsum7 :
      (∑ v : Fin 7, ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (v.val : ℚ) ^ (n - 2 - i)) =
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (0 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (1 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (2 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (3 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (4 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (5 : ℚ) ^ (n - 2 - i)) +
        (∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (6 : ℚ) ^ (n - 2 - i)) := by
    rw [Fin.sum_univ_seven]
    norm_num
  rw [hsum7]
  have hm : 1 ≤ n - 1 := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  have g0 := geom_sum_rat 0 (n - 1)
  have g1 := geom_sum_rat 1 (n - 1)
  have g2 := geom_sum_rat 2 (n - 1)
  have g3 := geom_sum_rat 3 (n - 1)
  have g4 := geom_sum_rat 4 (n - 1)
  have g5 := geom_sum_rat 5 (n - 1)
  have g6 := sum_six_rat (n - 1) hm
  rw [hsub] at g0 g1 g2 g3 g4 g5 g6
  have h0pow : (0 : ℚ) ^ (n - 1) = 0 := zero_pow (by omega)
  have h1pow : (1 : ℚ) ^ (n - 1) = 1 := one_pow _
  rw [h0pow] at g0
  rw [h1pow] at g1
  have s0 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (0 : ℚ) ^ (n - 2 - i) = (6 : ℚ) ^ (n - 1) / 6 := by
    linarith
  have s1 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (1 : ℚ) ^ (n - 2 - i) = ((6 : ℚ) ^ (n - 1) - 1) / 5 := by
    linarith
  have s2 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (2 : ℚ) ^ (n - 2 - i) = ((6 : ℚ) ^ (n - 1) - 2 ^ (n - 1)) / 4 := by
    linarith
  have s3 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (3 : ℚ) ^ (n - 2 - i) = ((6 : ℚ) ^ (n - 1) - 3 ^ (n - 1)) / 3 := by
    linarith
  have s4 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (4 : ℚ) ^ (n - 2 - i) = ((6 : ℚ) ^ (n - 1) - 4 ^ (n - 1)) / 2 := by
    linarith
  have s5 : ∑ i ∈ Finset.range (n - 1), (6 : ℚ) ^ i * (5 : ℚ) ^ (n - 2 - i) = (6 : ℚ) ^ (n - 1) - 5 ^ (n - 1) := by
    linarith
  rw [s0, s1, s2, s3, s4, s5, g6]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  push_cast
  have p2 : (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) := by rw [pow_succ']
  have p3 : (3 : ℚ) ^ (k + 2) = 3 * (3 : ℚ) ^ (k + 1) := by rw [pow_succ']
  have p4 : (4 : ℚ) ^ (k + 2) = 4 * (4 : ℚ) ^ (k + 1) := by rw [pow_succ']
  have p5 : (5 : ℚ) ^ (k + 2) = 5 * (5 : ℚ) ^ (k + 1) := by rw [pow_succ']
  have p6 : (6 : ℚ) ^ (k + 2) = 36 * (6 : ℚ) ^ k := by rw [pow_succ', pow_succ']; ring
  have p6' : (6 : ℚ) ^ (k + 1) = 6 * (6 : ℚ) ^ k := by rw [pow_succ']
  rw [p2, p3, p4, p5, p6, p6']
  ring

private lemma coeff_mul_X_pow (F : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (F * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_mul_X]
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, ih n]
      by_cases hkn : k ≤ n
      · rw [if_pos hkn, if_pos (Nat.succ_le_succ hkn), Nat.succ_sub_succ]
      · rw [if_neg hkn, if_neg (fun h => hkn (Nat.le_of_succ_le_succ h))]

private lemma coeff_X_pow_rat (k n : ℕ) :
    PowerSeries.coeff n ((X : PowerSeries ℚ) ^ k) = if n = k then 1 else 0 := by
  have h := coeff_mul_X_pow (1 : PowerSeries ℚ) k n
  rw [one_mul] at h
  rw [h]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [if_neg hnk, PowerSeries.coeff_one]
      have hne : n - k ≠ 0 := by omega
      simp [hne]
  · rw [if_neg hkn, if_neg (by omega)]

end OMA.P_oeis_a267230_R1_H1

open PowerSeries OMA.S_oeis_a267230 in
theorem OMA.solution : OMA.R_oeis_a267230_R1.H1 := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hP :
      ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) ^ 2 :
          PowerSeries ℚ) =
        1 - 27 * X + 301 * X ^ 2 - 1785 * X ^ 3 + 6034 * X ^ 4 - 11508 * X ^ 5 +
          11304 * X ^ 6 - 4320 * X ^ 7 := by ring
  have hQ :
      (X * (7 - 140 * X + 1099 * X ^ 2 - 4270 * X ^ 3 + 8428 * X ^ 4 - 7476 * X ^ 5 +
          1512 * X ^ 6 + 720 * X ^ 7) : PowerSeries ℚ) =
        7 * X - 140 * X ^ 2 + 1099 * X ^ 3 - 4270 * X ^ 4 + 8428 * X ^ 5 - 7476 * X ^ 6 +
          1512 * X ^ 7 + 720 * X ^ 8 := by ring
  change F * _ = _
  rw [hP, hQ]
  have hc : ∀ n : ℕ, PowerSeries.coeff n F = if n = 0 then (0 : ℚ) else (a n : ℚ) :=
    fun n => PowerSeries.coeff_mk n _
  have ha1 : (a 1 : ℚ) = 7 := by exact_mod_cast OMA.P_oeis_a267230_R1_H1.a_one
  have hmul :
      F * (1 - 27 * X + 301 * X ^ 2 - 1785 * X ^ 3 + 6034 * X ^ 4 - 11508 * X ^ 5 +
          11304 * X ^ 6 - 4320 * X ^ 7) =
        F - PowerSeries.C (27 : ℚ) * (F * X ^ 1) + PowerSeries.C (301 : ℚ) * (F * X ^ 2) -
          PowerSeries.C (1785 : ℚ) * (F * X ^ 3) + PowerSeries.C (6034 : ℚ) * (F * X ^ 4) -
          PowerSeries.C (11508 : ℚ) * (F * X ^ 5) + PowerSeries.C (11304 : ℚ) * (F * X ^ 6) -
          PowerSeries.C (4320 : ℚ) * (F * X ^ 7) := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs :
      (7 * X - 140 * X ^ 2 + 1099 * X ^ 3 - 4270 * X ^ 4 + 8428 * X ^ 5 - 7476 * X ^ 6 +
          1512 * X ^ 7 + 720 * X ^ 8 : PowerSeries ℚ) =
        PowerSeries.C (7 : ℚ) * (X ^ 1) - PowerSeries.C (140 : ℚ) * (X ^ 2) +
          PowerSeries.C (1099 : ℚ) * (X ^ 3) - PowerSeries.C (4270 : ℚ) * (X ^ 4) +
          PowerSeries.C (8428 : ℚ) * (X ^ 5) - PowerSeries.C (7476 : ℚ) * (X ^ 6) +
          PowerSeries.C (1512 : ℚ) * (X ^ 7) + PowerSeries.C (720 : ℚ) * (X ^ 8) := by
    simp only [map_ofNat, pow_one]
  have ha2 : (a 2 : ℚ) = 49 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha3 : (a 3 : ℚ) = 315 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha4 : (a 4 : ℚ) = 1981 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha5 : (a 5 : ℚ) = 12327 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha6 : (a 6 : ℚ) = 76237 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha7 : (a 7 : ℚ) = 469623 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  have ha8 : (a 8 : ℚ) = 2884909 := by
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by decide)]; norm_num
  rw [hmul, hrhs]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul,
    OMA.P_oeis_a267230_R1_H1.coeff_mul_X_pow, OMA.P_oeis_a267230_R1_H1.coeff_X_pow_rat, hc]
  by_cases hn9 : n < 9
  · interval_cases n <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show ¬ (m + 9 = 0) by omega, show ¬ (m + 9 = 1) by omega,
      show ¬ (m + 9 = 2) by omega, show ¬ (m + 9 = 3) by omega,
      show ¬ (m + 9 = 4) by omega, show ¬ (m + 9 = 5) by omega,
      show ¬ (m + 9 = 6) by omega, show ¬ (m + 9 = 7) by omega,
      show ¬ (m + 9 = 8) by omega,
      show 1 ≤ m + 9 by omega, show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega,
      show 4 ≤ m + 9 by omega, show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega,
      show 7 ≤ m + 9 by omega,
      show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
      show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega,
      show m + 9 - 7 = m + 2 by omega,
      show ¬ (m + 8 = 0) by omega, show ¬ (m + 7 = 0) by omega,
      show ¬ (m + 6 = 0) by omega, show ¬ (m + 5 = 0) by omega,
      show ¬ (m + 4 = 0) by omega, show ¬ (m + 3 = 0) by omega,
      show ¬ (m + 2 = 0) by omega, ↓reduceIte]
    rw [OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 9),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 8),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 7),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 6),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 5),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 4),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 3),
      OMA.P_oeis_a267230_R1_H1.a_closed_form (by omega : 1 < m + 2)]
    simp only [pow_add]
    push_cast
    ring
