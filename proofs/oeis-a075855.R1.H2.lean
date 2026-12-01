import OMAReductions.R_oeis_a075855_R1
import Mathlib

/-!
# Longest diagonal path on an even-order chessboard (OEIS A075855)

We prove `OMA.R_oeis_a075855_R1.H2`: for every `k > 0`, the greatest length of a simple diagonal
path of black squares on a `(2k) × (2k)` chessboard is `2 * k ^ 2 - k + 1`.

1. Upper bound: let `S` be the set of `(k ^ 2 - k)` black squares `(x, y)` with either
   `x % 2 = 1 ∧ x + y ≤ 2 * k - 2` or `x % 2 = 0 ∧ 2 * k ≤ x + y`. For any simple diagonal path `p`
   of length `m`, each of its `m - 1` edges either:
   - has at least one endpoint in `S` (injecting into `S × Bool`, at most `2 * (k ^ 2 - k)` edges),
   - or has both endpoints outside `S`, in which case it must be one of the `k` disjoint crossing
     edges `{(2a, 2(k - 1 - a)), (2a + 1, 2(k - 1 - a) + 1)}` (injecting into `Finset.range k`,
     at most `k` edges).
   Hence `m - 1 ≤ 2 * (k ^ 2 - k) + k = 2 * k ^ 2 - k`, so `m ≤ 2 * k ^ 2 - k + 1`.
2. Construction: by 2-step induction (`k = 1`, `k = 2`, and `k → k + 2`), we construct a simple
   diagonal path list of length `2 * k ^ 2 - k + 1` starting at `(2 * k - 2, 0)` by prepending an
   explicit `(8 * k + 6)`-vertex outer spiral collar to the `(+2, +2)`-shifted `k`-path.
-/

open OMA.S_oeis_a075855

namespace A075855H2Proof

private def inS (k : ℕ) (p : Square) : Prop :=
  Black (2 * k) (2 * k) p ∧
    ((p.1 % 2 = 1 ∧ p.1 + p.2 ≤ 2 * k - 2) ∨ (p.1 % 2 = 0 ∧ 2 * k ≤ p.1 + p.2))

private instance (k : ℕ) (p : Square) : Decidable (inS k p) := by
  unfold inS Black
  infer_instance

private lemma card_tri (k : ℕ) :
    (((Finset.range k) ×ˢ (Finset.range k)).filter (fun ab : ℕ × ℕ => ab.1 + ab.2 < k)).card =
      k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter
          (fun ab : ℕ × ℕ => ab.1 + ab.2 < k + 1)) =
        (((Finset.range k) ×ˢ (Finset.range k)).filter (fun ab : ℕ × ℕ => ab.1 + ab.2 < k)) ∪
        ((Finset.range (k + 1)).image (fun a => (a, k - a))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hlt : a + b < k
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨a, ha, Prod.ext rfl (by omega)⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have h1 : a' = a := congrArg Prod.fst heq
          have h2 : k - a' = b := congrArg Prod.snd heq
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint
        (((Finset.range k) ×ˢ (Finset.range k)).filter (fun ab : ℕ × ℕ => ab.1 + ab.2 < k))
        ((Finset.range (k + 1)).image (fun a => (a, k - a))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨a', ha', heq⟩
      have ha_eq : a' = a := congrArg Prod.fst heq
      have hb_eq : k - a' = b := congrArg Prod.snd heq
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih]
    have himg : ((Finset.range (k + 1)).image (fun a => (a, k - a))).card = k + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a₁ _ a₂ _ heq
        exact congrArg Prod.fst heq
    rw [himg]
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    obtain ⟨q, hq⟩ := heven
    have h1 : k * (k + 1) / 2 = q := by omega
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) := by nlinarith
    omega

private lemma card_S (k : ℕ) (hk : 0 < k) :
    (((Finset.range (2 * k)) ×ˢ (Finset.range (2 * k))).filter (inS k)).card = k ^ 2 - k := by
  let S1 := ((Finset.range (k - 1)) ×ˢ (Finset.range (k - 1))).filter
    (fun ab : ℕ × ℕ => ab.1 + ab.2 < k - 1)
  let S2 := ((Finset.range (k - 1)) ×ˢ (Finset.range (k - 1))).filter
    (fun ab : ℕ × ℕ => ab.1 + ab.2 < k - 1)
  let f1 : ℕ × ℕ → Square := fun ab => (2 * ab.1 + 1, 2 * ab.2 + 1)
  let f2 : ℕ × ℕ → Square := fun ab => (2 * (k - 1 - ab.1), 2 * (k - 1 - ab.2))
  have hEq : (((Finset.range (2 * k)) ×ˢ (Finset.range (2 * k))).filter (inS k)) =
      (S1.image f1) ∪ (S2.image f2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
      Finset.mem_image, S1, S2, f1, f2, inS, Black]
    constructor
    · rintro ⟨⟨hx, hy⟩, ⟨_, _, hpar⟩, (⟨hodd, hsum⟩ | ⟨heven, hsum⟩)⟩
      · left
        refine ⟨(x / 2, y / 2), ⟨⟨by omega, by omega⟩, by omega⟩, Prod.ext (by omega) (by omega)⟩
      · right
        refine ⟨(k - 1 - x / 2, k - 1 - y / 2), ⟨⟨by omega, by omega⟩, by omega⟩,
          Prod.ext (by omega) (by omega)⟩
    · rintro (⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, heq⟩ | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, heq⟩)
      · have hx : 2 * a + 1 = x := congrArg Prod.fst heq
        have hy : 2 * b + 1 = y := congrArg Prod.snd heq
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · have hx : 2 * (k - 1 - a) = x := congrArg Prod.fst heq
        have hy : 2 * (k - 1 - b) = y := congrArg Prod.snd heq
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  have hdisj : Disjoint (S1.image f1) (S2.image f2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image, f1, f2] at h1 h2
    rcases h1 with ⟨⟨a1, b1⟩, _, rfl⟩
    rcases h2 with ⟨⟨a2, b2⟩, _, heq⟩
    have hf := congrArg Prod.fst heq
    omega
  rw [hEq, Finset.card_union_of_disjoint hdisj]
  have hc1 : (S1.image f1).card = S1.card := by
    apply Finset.card_image_of_injOn
    intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [f1] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hc2 : (S2.image f2).card = S2.card := by
    apply Finset.card_image_of_injOn
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, S2] at h1 h2
    have hf := congrArg Prod.fst heq
    have hs := congrArg Prod.snd heq
    dsimp only [f2] at hf hs
    exact Prod.ext (by omega) (by omega)
  rw [hc1, hc2, card_tri (k - 1)]
  have heven : 2 ∣ (k - 1) * (k - 1 + 1) := by
    rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (k - 1 + 1), by rw [hm]; ring⟩
    · exact ⟨(k - 1) * (m + 1), by rw [hm]; ring⟩
  obtain ⟨q, hq⟩ := heven
  have hdiv : (k - 1) * (k - 1 + 1) / 2 = q := by omega
  have hsq : k ^ 2 - k = (k - 1) * (k - 1 + 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have : (k' + 1) ^ 2 = k' * (k' + 1) + (k' + 1) := by ring
      omega
  omega

private lemma crossing_edge {k : ℕ} {u v : Square} (hk : 0 < k)
    (hu : Black (2 * k) (2 * k) u) (hv : Black (2 * k) (2 * k) v)
    (hadj : Adjacent u v) (hnu : ¬ inS k u) (hnv : ¬ inS k v) :
    (u.1 % 2 = 0 ∧ u.1 + u.2 = 2 * k - 2 ∧ v = (u.1 + 1, u.2 + 1)) ∨
    (v.1 % 2 = 0 ∧ v.1 + v.2 = 2 * k - 2 ∧ u = (v.1 + 1, v.2 + 1)) := by
  have hnu' : ¬ ((u.1 % 2 = 1 ∧ u.1 + u.2 ≤ 2 * k - 2) ∨ (u.1 % 2 = 0 ∧ 2 * k ≤ u.1 + u.2)) :=
    fun h => hnu ⟨hu, h⟩
  have hnv' : ¬ ((v.1 % 2 = 1 ∧ v.1 + v.2 ≤ 2 * k - 2) ∨ (v.1 % 2 = 0 ∧ 2 * k ≤ v.1 + v.2)) :=
    fun h => hnv ⟨hv, h⟩
  unfold Black at hu hv
  unfold Adjacent Step at hadj
  rcases hadj with ⟨h1, h2⟩
  by_cases hu0 : u.1 % 2 = 0
  · left
    refine ⟨hu0, ?_, Prod.ext ?_ ?_⟩ <;> omega
  · right
    refine ⟨by omega, ?_, Prod.ext ?_ ?_⟩ <;> omega

private lemma upper_even (k : ℕ) (hk : 0 < k) :
    ∀ m ∈ lengths (2 * k) (2 * k), m ≤ 2 * k ^ 2 - k + 1 := by
  rintro m ⟨p, hblk, hinj, hadj⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · omega
  let Sset := ((Finset.range (2 * k)) ×ˢ (Finset.range (2 * k))).filter (inS k)
  let E := Finset.range (m - 1)
  let E_cross := E.filter (fun i => ¬ inS k (p i) ∧ ¬ inS k (p (i + 1)))
  let E_touch := E.filter (fun i => inS k (p i) ∨ inS k (p (i + 1)))
  have hE_union : E = E_cross ∪ E_touch := by
    ext i
    simp only [E_cross, E_touch, Finset.mem_union, Finset.mem_filter]
    tauto
  have hE_disj : Disjoint E_cross E_touch := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [E_cross, E_touch, Finset.mem_filter] at h1 h2
    tauto
  have hcard_E : m - 1 = E_cross.card + E_touch.card := by
    rw [← Finset.card_union_of_disjoint hE_disj, ← hE_union]
    simp [E]
  have hcross_le : E_cross.card ≤ k := by
    let g : ℕ → ℕ := fun i => if (p i).1 % 2 = 0 then (p i).1 / 2 else (p (i + 1)).1 / 2
    have hmaps : ∀ i ∈ E_cross, g i ∈ Finset.range k := by
      intro i hi
      simp only [E_cross, E, Finset.mem_filter, Finset.mem_range] at hi
      have hb1 := hblk i (by omega)
      have hb2 := hblk (i + 1) (by omega)
      unfold Black at hb1 hb2
      rw [Finset.mem_range]
      dsimp [g]
      split_ifs <;> omega
    have hginj : Set.InjOn g E_cross := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, E_cross, E, Finset.mem_filter, Finset.mem_range] at hi hj
      have hci := crossing_edge hk (hblk i (by omega)) (hblk (i + 1) (by omega))
        (hadj i (by omega)) hi.2.1 hi.2.2
      have hcj := crossing_edge hk (hblk j (by omega)) (hblk (j + 1) (by omega))
        (hadj j (by omega)) hj.2.1 hj.2.2
      rcases hci with ⟨hi0, hisum, hiv⟩ | ⟨hi0, hisum, hiu⟩ <;>
      rcases hcj with ⟨hj0, hjsum, hjv⟩ | ⟨hj0, hjsum, hju⟩
      · have hpeq : p i = p j := by
          dsimp [g] at heq
          rw [if_pos hi0, if_pos hj0] at heq
          exact Prod.ext (by omega) (by omega)
        exact hinj i (by omega) j (by omega) hpeq
      · exfalso
        have hpeq1 : p i = p (j + 1) := by
          dsimp [g] at heq
          have hj1 : (p j).1 % 2 ≠ 0 := by rw [hju]; omega
          rw [if_pos hi0, if_neg hj1] at heq
          exact Prod.ext (by omega) (by omega)
        have hpeq2 : p (i + 1) = p j := by
          rw [hiv, hju, hpeq1]
        have he1 := hinj i (by omega) (j + 1) (by omega) hpeq1
        have he2 := hinj (i + 1) (by omega) j (by omega) hpeq2
        omega
      · exfalso
        have hpeq1 : p (i + 1) = p j := by
          dsimp [g] at heq
          have hi1 : (p i).1 % 2 ≠ 0 := by rw [hiu]; omega
          rw [if_neg hi1, if_pos hj0] at heq
          exact Prod.ext (by omega) (by omega)
        have hpeq2 : p i = p (j + 1) := by
          rw [hiu, hjv, hpeq1]
        have he1 := hinj (i + 1) (by omega) j (by omega) hpeq1
        have he2 := hinj i (by omega) (j + 1) (by omega) hpeq2
        omega
      · have hpeq : p (i + 1) = p (j + 1) := by
          dsimp [g] at heq
          have hi1 : (p i).1 % 2 ≠ 0 := by rw [hiu]; omega
          have hj1 : (p j).1 % 2 ≠ 0 := by rw [hju]; omega
          rw [if_neg hi1, if_neg hj1] at heq
          exact Prod.ext (by omega) (by omega)
        have := hinj (i + 1) (by omega) (j + 1) (by omega) hpeq
        omega
    have hle := Finset.card_le_card_of_injOn g hmaps hginj
    simpa using hle
  have htouch_le : E_touch.card ≤ 2 * (k ^ 2 - k) := by
    let h : ℕ → Square × Bool := fun i =>
      if inS k (p i) then (p i, false) else (p (i + 1), true)
    have hmaps : ∀ i ∈ E_touch, h i ∈ Sset ×ˢ (Finset.univ : Finset Bool) := by
      intro i hi
      simp only [E_touch, E, Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Sset, Finset.mem_filter,
        Finset.mem_range, h]
      split_ifs with hpi
      · have hb := hblk i (by omega)
        unfold Black at hb
        dsimp only
        exact ⟨⟨by omega, by omega⟩, hpi⟩
      · have hp1 : inS k (p (i + 1)) := by tauto
        have hb := hblk (i + 1) (by omega)
        unfold Black at hb
        dsimp only
        exact ⟨⟨by omega, by omega⟩, hp1⟩
    have hhinj : Set.InjOn h E_touch := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, E_touch, E, Finset.mem_filter, Finset.mem_range] at hi hj
      dsimp [h] at heq
      split_ifs at heq with hpi hpj hpj
      · exact hinj i (by omega) j (by omega) (congrArg Prod.fst heq)
      · have hs := congrArg Prod.snd heq; simp at hs
      · have hs := congrArg Prod.snd heq; simp at hs
      · have := hinj (i + 1) (by omega) (j + 1) (by omega) (congrArg Prod.fst heq)
        omega
    have hle := Finset.card_le_card_of_injOn h hmaps hhinj
    rw [Finset.card_product, card_S k hk] at hle
    have hbool : (Finset.univ : Finset Bool).card = 2 := by decide
    rw [hbool] at hle
    omega
  have hk2 : k ≤ k ^ 2 := by
    nlinarith
  omega

private def shiftSq (p : Square) : Square := (p.1 + 2, p.2 + 2)

private def leg1 (k : ℕ) : List Square :=
  (List.range (k + 1)).flatMap fun j => [(2 * k + 3, 2 * j + 1), (2 * k + 2, 2 * j + 2)]

private def leg2 (k : ℕ) : List Square :=
  ((List.range k).flatMap fun j => [(2 * k + 1 - 2 * j, 2 * k + 3), (2 * k - 2 * j, 2 * k + 2)]) ++
    [(1, 2 * k + 3)]

private def leg3 (k : ℕ) : List Square :=
  (List.range (k + 1)).flatMap fun j => [(0, 2 * k + 2 - 2 * j), (1, 2 * k + 1 - 2 * j)]

private def leg4 (k : ℕ) : List Square :=
  (List.range k).flatMap fun j => [(2 * j + 2, 0), (2 * j + 3, 1)]

private def collar (k : ℕ) : List Square :=
  [(2 * k + 2, 0)] ++ leg1 k ++ leg2 k ++ leg3 k ++ leg4 k

private def evenPathList : ℕ → List Square
  | 0 => []
  | 1 => [(0, 0), (1, 1)]
  | 2 => [(2, 0), (3, 1), (2, 2), (1, 3), (0, 2), (1, 1), (0, 0)]
  | k + 3 => collar (k + 1) ++ (evenPathList (k + 1)).map shiftSq

private lemma flatMap_pair_length {α : Type*} (n : ℕ) (f g : ℕ → α) :
    ((List.range n).flatMap fun j => [f j, g j]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

private lemma collar_length (k : ℕ) : (collar k).length = 8 * k + 6 := by
  unfold collar leg1 leg2 leg3 leg4
  simp only [List.length_append, List.length_singleton, flatMap_pair_length]
  omega

private lemma evenPathList_length : ∀ k : ℕ, 0 < k → (evenPathList k).length = 2 * k ^ 2 - k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | k' + 3 =>
      have hk1 : 0 < k' + 1 := by omega
      have hprev := ih (k' + 1) (by omega) hk1
      simp only [evenPathList, List.length_append, List.length_map, collar_length, hprev]
      have hle : k' + 1 ≤ 2 * (k' + 1) ^ 2 := by nlinarith
      have hle2 : k' + 3 ≤ 2 * (k' + 3) ^ 2 := by nlinarith
      have hsq : (k' + 3) ^ 2 = (k' + 1) ^ 2 + 4 * (k' + 1) + 4 := by ring
      omega

private lemma flatMap_pair_nodup {n : ℕ} {f g : ℕ → Square}
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hg : ∀ i < n, ∀ j < n, g i = g j → i = j)
    (hfg : ∀ i < n, ∀ j < n, f i ≠ g j) :
    ((List.range n).flatMap fun j => [f j, g j]).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.nodup_append]
    refine ⟨ih (fun i hi j hj => hf i (by omega) j (by omega))
        (fun i hi j hj => hg i (by omega) j (by omega))
        (fun i hi j hj => hfg i (by omega) j (by omega)), ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]
      exact hfg n (by omega) n (by omega)
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with ⟨j, hj, rfl | rfl⟩
      · rcases hy with h1 | h2
        · have := hf j (by omega) n (by omega) h1; omega
        · exact hfg j (by omega) n (by omega) h2
      · rcases hy with h1 | h2
        · exact hfg n (by omega) j (by omega) h1.symm
        · have := hg j (by omega) n (by omega) h2; omega

private lemma flatMap_pair_adj {n : ℕ} {f g : ℕ → Square}
    (hfg : ∀ j < n, Adjacent (f j) (g j))
    (hgf : ∀ j, j + 1 < n → Adjacent (g j) (f (j + 1))) :
    ((List.range n).flatMap fun j => [f j, g j]).IsChain Adjacent := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases n with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact List.isChain_cons_cons.2 ⟨hfg 0 (by omega), List.isChain_singleton _⟩
    | succ m =>
      have hch1 := ih (fun j hj => hfg j (by omega)) (fun j hj => hgf j (by omega))
      have hch2 : [f (m + 1), g (m + 1)].IsChain Adjacent :=
        List.isChain_cons_cons.2 ⟨hfg (m + 1) (by omega), List.isChain_singleton _⟩
      refine List.IsChain.append hch1 hch2 ?_
      intro x hx y hy
      have hlast : ((List.range (m + 1)).flatMap fun j => [f j, g j]).getLast? = some (g m) := by
        rw [List.range_succ, List.flatMap_append]
        simp
      rw [hlast] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact hgf m (by omega)

private lemma evenPathList_head :
    ∀ k : ℕ, 0 < k → (evenPathList k).head? = some (2 * k - 2, 0) := by
  intro k hk
  match k with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | k' + 3 =>
    simp [evenPathList, collar]
    omega

private lemma leg1_mem {k : ℕ} {p : Square} (hp : p ∈ leg1 k) :
    Black (2 * (k + 2)) (2 * (k + 2)) p ∧ 2 * k + 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * k + 2 := by
  simp only [leg1, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨j, hj, rfl | rfl⟩ <;> (unfold Black; dsimp only; omega)

private lemma leg2_mem {k : ℕ} {p : Square} (hp : p ∈ leg2 k) :
    Black (2 * (k + 2)) (2 * (k + 2)) p ∧ 1 ≤ p.1 ∧ p.1 ≤ 2 * k + 1 ∧ 2 * k + 2 ≤ p.2 := by
  simp only [leg2, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with ⟨j, hj, rfl | rfl⟩ | rfl <;> (unfold Black; dsimp only; omega)

private lemma leg3_mem {k : ℕ} {p : Square} (hp : p ∈ leg3 k) :
    Black (2 * (k + 2)) (2 * (k + 2)) p ∧ p.1 ≤ 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * k + 2 ∧
      (p.1 = 1 → p.2 ≤ 2 * k + 1) := by
  simp only [leg3, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨j, hj, rfl | rfl⟩ <;> (unfold Black; dsimp only; omega)

private lemma leg4_mem {k : ℕ} {p : Square} (hp : p ∈ leg4 k) :
    Black (2 * (k + 2)) (2 * (k + 2)) p ∧ 2 ≤ p.1 ∧ p.1 ≤ 2 * k + 1 ∧ p.2 ≤ 1 := by
  simp only [leg4, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨j, hj, rfl | rfl⟩ <;> (unfold Black; dsimp only; omega)

private lemma collar_mem {k : ℕ} {p : Square} (hp : p ∈ collar k) :
    Black (2 * (k + 2)) (2 * (k + 2)) p ∧
      (p.1 ≤ 1 ∨ 2 * k + 2 ≤ p.1 ∨ p.2 ≤ 1 ∨ 2 * k + 2 ≤ p.2) := by
  simp only [collar, List.mem_append, List.mem_singleton] at hp
  rcases hp with (((rfl | h1) | h2) | h3) | h4
  · exact ⟨by unfold Black; dsimp only; omega, by omega⟩
  · have h := leg1_mem h1; exact ⟨h.1, by omega⟩
  · have h := leg2_mem h2; exact ⟨h.1, by omega⟩
  · have h := leg3_mem h3; exact ⟨h.1, by omega⟩
  · have h := leg4_mem h4; exact ⟨h.1, by omega⟩

private lemma collar_nodup (k : ℕ) : (collar k).Nodup := by
  have h1 : (leg1 k).Nodup := by
    apply flatMap_pair_nodup
    · intro i _ j _ h; have := congrArg Prod.snd h; omega
    · intro i _ j _ h; have := congrArg Prod.snd h; omega
    · intro i _ j _ h; have := congrArg Prod.fst h; omega
  have h2 : (leg2 k).Nodup := by
    unfold leg2
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · apply flatMap_pair_nodup
      · intro i hi j hj h; have := congrArg Prod.fst h; omega
      · intro i hi j hj h; have := congrArg Prod.fst h; omega
      · intro i _ j _ h; have := congrArg Prod.snd h; omega
    · intro x hx y hy heq
      subst heq
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      subst hy
      rcases hx with ⟨j, hj, h | h⟩ <;> (have := congrArg Prod.fst h; omega)
  have h3 : (leg3 k).Nodup := by
    apply flatMap_pair_nodup
    · intro i hi j hj h; have := congrArg Prod.snd h; omega
    · intro i hi j hj h; have := congrArg Prod.snd h; omega
    · intro i _ j _ h; have := congrArg Prod.fst h; omega
  have h4 : (leg4 k).Nodup := by
    apply flatMap_pair_nodup
    · intro i _ j _ h; have := congrArg Prod.fst h; omega
    · intro i _ j _ h; have := congrArg Prod.fst h; omega
    · intro i _ j _ h; have := congrArg Prod.snd h; omega
  unfold collar
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨List.nodup_singleton _, h1, ?_⟩, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_singleton] at hx; subst hx
    have := leg1_mem hy; omega
  · intro x hx y hy hxy; subst hxy
    have h2m := leg2_mem hy
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | h1m
    · omega
    · have := leg1_mem h1m; omega
  · intro x hx y hy hxy; subst hxy
    have h3m := leg3_mem hy
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (rfl | h1m) | h2m
    · omega
    · have := leg1_mem h1m; omega
    · have := leg2_mem h2m; omega
  · intro x hx y hy hxy; subst hxy
    have h4m := leg4_mem hy
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with ((rfl | h1m) | h2m) | h3m
    · omega
    · have := leg1_mem h1m; omega
    · have := leg2_mem h2m; omega
    · have := leg3_mem h3m; omega

private lemma collar_chain {k : ℕ} (hk : 1 ≤ k) : (collar k).IsChain Adjacent := by
  have hc1 : (leg1 k).IsChain Adjacent := by
    apply flatMap_pair_adj
    · intro j _; unfold Adjacent Step; dsimp only; omega
    · intro j _; unfold Adjacent Step; dsimp only; omega
  have hc2 : (leg2 k).IsChain Adjacent := by
    unfold leg2
    have hpre : ((List.range k).flatMap fun j =>
        [(2 * k + 1 - 2 * j, 2 * k + 3), (2 * k - 2 * j, 2 * k + 2)]).IsChain Adjacent := by
      apply flatMap_pair_adj
      · intro j hj; unfold Adjacent Step; dsimp only; omega
      · intro j hj; unfold Adjacent Step; dsimp only; omega
    refine List.IsChain.append hpre (List.isChain_singleton _) ?_
    intro x hx y hy
    have hlast : ((List.range k).flatMap fun j =>
        [(2 * k + 1 - 2 * j, 2 * k + 3), (2 * k - 2 * j, 2 * k + 2)]).getLast? =
        some (2, 2 * k + 2) := by
      rw [show List.range k = List.range ((k - 1) + 1) by congr 1; omega,
        List.range_succ, List.flatMap_append]
      simp [show 2 * k - 2 * (k - 1) = 2 by omega]
    rw [hlast] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx hy
    unfold Adjacent Step; dsimp only; omega
  have hc3 : (leg3 k).IsChain Adjacent := by
    apply flatMap_pair_adj
    · intro j hj; unfold Adjacent Step; dsimp only; omega
    · intro j hj; unfold Adjacent Step; dsimp only; omega
  have hc4 : (leg4 k).IsChain Adjacent := by
    apply flatMap_pair_adj
    · intro j _; unfold Adjacent Step; dsimp only; omega
    · intro j _; unfold Adjacent Step; dsimp only; omega
  have h1_head : (leg1 k).head? = some (2 * k + 3, 1) := by
    unfold leg1
    rw [show k + 1 = 1 + k by omega, List.range_add]
    simp
  have h1_last : (leg1 k).getLast? = some (2 * k + 2, 2 * k + 2) := by
    unfold leg1
    rw [List.range_succ, List.flatMap_append]
    simp
  have h2_head : (leg2 k).head? = some (2 * k + 1, 2 * k + 3) := by
    unfold leg2
    rw [show List.range k = List.range (1 + (k - 1)) by congr 1; omega, List.range_add]
    simp
  have h2_last : (leg2 k).getLast? = some (1, 2 * k + 3) := by
    unfold leg2
    simp
  have h3_head : (leg3 k).head? = some (0, 2 * k + 2) := by
    unfold leg3
    rw [show k + 1 = 1 + k by omega, List.range_add]
    simp
  have h3_last : (leg3 k).getLast? = some (1, 1) := by
    unfold leg3
    rw [List.range_succ, List.flatMap_append]
    simp [show 2 * k + 1 - 2 * k = 1 by omega]
  have h4_head : (leg4 k).head? = some (2, 0) := by
    unfold leg4
    rw [show List.range k = List.range (1 + (k - 1)) by congr 1; omega, List.range_add]
    simp
  unfold collar
  have ha1 : ([(2 * k + 2, 0)] ++ leg1 k).IsChain Adjacent := by
    refine List.IsChain.append (List.isChain_singleton _) hc1 ?_
    intro x hx y hy
    rw [h1_head] at hy
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    unfold Adjacent Step; dsimp only; omega
  have ha2 : ([(2 * k + 2, 0)] ++ leg1 k ++ leg2 k).IsChain Adjacent := by
    refine List.IsChain.append ha1 hc2 ?_
    intro x hx y hy
    have hlast : ([(2 * k + 2, 0)] ++ leg1 k).getLast? = some (2 * k + 2, 2 * k + 2) := by
      rw [List.getLast?_append_of_ne_nil]
      · exact h1_last
      · intro h; rw [h] at h1_head; simp at h1_head
    rw [hlast] at hx
    rw [h2_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    unfold Adjacent Step; dsimp only; omega
  have ha3 : ([(2 * k + 2, 0)] ++ leg1 k ++ leg2 k ++ leg3 k).IsChain Adjacent := by
    refine List.IsChain.append ha2 hc3 ?_
    intro x hx y hy
    have hlast : ([(2 * k + 2, 0)] ++ leg1 k ++ leg2 k).getLast? = some (1, 2 * k + 3) := by
      rw [List.getLast?_append_of_ne_nil]
      · exact h2_last
      · intro h; rw [h] at h2_head; simp at h2_head
    rw [hlast] at hx
    rw [h3_head] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    unfold Adjacent Step; dsimp only; omega
  refine List.IsChain.append ha3 hc4 ?_
  intro x hx y hy
  have hlast : ([(2 * k + 2, 0)] ++ leg1 k ++ leg2 k ++ leg3 k).getLast? = some (1, 1) := by
    rw [List.getLast?_append_of_ne_nil]
    · exact h3_last
    · intro h; rw [h] at h3_head; simp at h3_head
  rw [hlast] at hx
  rw [h4_head] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy
  unfold Adjacent Step; dsimp only; omega

private lemma collar_last {k : ℕ} (hk : 1 ≤ k) : (collar k).getLast? = some (2 * k + 1, 1) := by
  have h4_last : (leg4 k).getLast? = some (2 * k + 1, 1) := by
    unfold leg4
    rw [show List.range k = List.range ((k - 1) + 1) by congr 1; omega,
      List.range_succ, List.flatMap_append]
    simp [show 2 * (k - 1) + 3 = 2 * k + 1 by omega]
  unfold collar
  rw [List.getLast?_append_of_ne_nil]
  · exact h4_last
  · intro h; rw [h] at h4_last; simp at h4_last

private lemma evenPathList_props :
    ∀ k : ℕ, 0 < k →
      (∀ p ∈ evenPathList k, Black (2 * k) (2 * k) p) ∧
      (evenPathList k).Nodup ∧
      (evenPathList k).IsChain Adjacent := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => omega
    | 1 =>
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [evenPathList, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (unfold Black; dsimp only; omega)
      · decide
      · refine List.isChain_cons_cons.2 ⟨?_, List.isChain_singleton _⟩
        unfold Adjacent Step; dsimp only; omega
    | 2 =>
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [evenPathList, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (unfold Black; dsimp only; omega)
      · decide
      · simp only [evenPathList, List.isChain_cons_cons, List.isChain_singleton, and_true]
        unfold Adjacent Step
        decide
    | k' + 3 =>
      have hk1 : 0 < k' + 1 := by omega
      obtain ⟨hblk, hnd, hch⟩ := ih (k' + 1) (by omega) hk1
      have hshift_blk : ∀ p ∈ (evenPathList (k' + 1)).map shiftSq,
          Black (2 * (k' + 3)) (2 * (k' + 3)) p ∧
            2 ≤ p.1 ∧ p.1 ≤ 2 * (k' + 1) + 1 ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 * (k' + 1) + 1 := by
        intro p hp
        simp only [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hqb := hblk q hq
        unfold Black at hqb ⊢
        unfold shiftSq
        dsimp only
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [evenPathList, List.mem_append] at hp
        rcases hp with hc | hs
        · exact (collar_mem hc).1
        · exact (hshift_blk p hs).1
      · simp only [evenPathList]
        rw [List.nodup_append]
        refine ⟨collar_nodup (k' + 1), ?_, ?_⟩
        · exact hnd.map fun a b hab =>
            Prod.ext (by have := congrArg Prod.fst hab; unfold shiftSq at this; omega)
              (by have := congrArg Prod.snd hab; unfold shiftSq at this; omega)
        · intro x hx y hy hxy
          subst hxy
          have h1 := (collar_mem hx).2
          have h2 := (hshift_blk x hy).2
          omega
      · simp only [evenPathList]
        have hch_shift : ((evenPathList (k' + 1)).map shiftSq).IsChain Adjacent := by
          rw [List.isChain_map]
          refine hch.imp fun a b hab => ?_
          unfold Adjacent Step at hab ⊢
          unfold shiftSq
          dsimp only
          omega
        refine List.IsChain.append (collar_chain (by omega)) hch_shift ?_
        intro x hx y hy
        rw [collar_last (by omega)] at hx
        have hhd : ((evenPathList (k' + 1)).map shiftSq).head? = some (2 * (k' + 1), 2) := by
          rw [List.head?_map, evenPathList_head (k' + 1) hk1]
          simp [shiftSq]
        rw [hhd] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        unfold Adjacent Step; dsimp only; omega

private lemma mem_even (k : ℕ) (hk : 0 < k) :
    2 * k ^ 2 - k + 1 ∈ lengths (2 * k) (2 * k) := by
  let L := evenPathList k
  have hlen : L.length = 2 * k ^ 2 - k + 1 := evenPathList_length k hk
  obtain ⟨hblk, hnd, hch⟩ := evenPathList_props k hk
  refine ⟨fun i => L.getD i (0, 0), ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < L.length := by omega
    dsimp only
    rw [List.getD_eq_getElem _ _ hi']
    exact hblk _ (List.getElem_mem hi')
  · intro i hi j hj heq
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    dsimp only at heq
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
    exact (List.Nodup.getElem_inj_iff hnd).1 heq
  · intro i hi
    have hi1 : i < L.length := by omega
    have hi2 : i + 1 < L.length := by omega
    dsimp only
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]
    exact List.isChain_iff_getElem.1 hch i hi2

end A075855H2Proof

theorem OMA.solution : OMA.R_oeis_a075855_R1.H2 := by
  intro k hk
  exact ⟨A075855H2Proof.mem_even k hk, A075855H2Proof.upper_even k hk⟩
