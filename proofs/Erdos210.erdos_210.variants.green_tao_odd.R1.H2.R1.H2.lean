import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1

/-!
# Ordinary lines through a rich line: the case with no three collinear points off the line

Let `m` points of the set lie on a line `L` and `m + 1` points off it, with no three of the
latter collinear. Every point `x` of `L` splits the outer points into classes (the lines through
`x`) of size one or two, and each class of size one gives an ordinary line.

* If `m` is even, `m + 1` is odd, so every `x` has a class of size one.
* If `m` is odd, every `x` has an even number of classes of size one. When there is none, the
  projective chart `p ↦ (μ p / λ p, 1 / λ p)` (which sends `L` to infinity) turns the lines
  through `x` into the level sets of a linear form, and both supporting lines of the outer points
  in that direction contain exactly two of them. Such supporting pairs are distinct for distinct
  directions and each point belongs to at most two of them, so at most `(m + 1) / 2` points of
  `L` have no class of size one.
-/

namespace ParityHull

open Finset EuclideanGeometry
open scoped Classical

/-- Two other points strictly on one side of a supporting line through the origin and `(x, y)`
have cross products with `(x, y)` of the same sign. -/
lemma side {τ σ x y u₁ u₂ w₁ w₂ : ℝ} (hσ : σ ≠ 0) (h0 : σ * (x - τ * y) = 0)
    (hne : x ≠ 0 ∨ y ≠ 0) (hu : σ * (u₁ - τ * u₂) < 0) (hw : σ * (w₁ - τ * w₂) < 0) :
    0 < (x * u₂ - y * u₁) * (x * w₂ - y * w₁) := by
  have hx : x = τ * y := by
    have := (mul_eq_zero.mp h0).resolve_left hσ
    linarith
  have hy : y ≠ 0 := by
    intro h
    rcases hne with h' | h'
    · exact h' (by rw [hx, h, mul_zero])
    · exact h' h
  have key : (x * u₂ - y * u₁) * (x * w₂ - y * w₁)
      = y ^ 2 * ((u₁ - τ * u₂) * (w₁ - τ * w₂)) := by
    rw [hx]; ring
  have hpos : 0 < (u₁ - τ * u₂) * (w₁ - τ * w₂) := by
    have h := mul_pos_of_neg_of_neg hu hw
    have e : σ * (u₁ - τ * u₂) * (σ * (w₁ - τ * w₂))
        = σ ^ 2 * ((u₁ - τ * u₂) * (w₁ - τ * w₂)) := by ring
    rw [e] at h
    exact pos_of_mul_pos_right h (sq_nonneg σ)
  rw [key]
  exact mul_pos (by positivity) hpos

/-- The combinatorial statement in affine coordinates `(U, V)`: the directions are the numbers
`τ ∈ T` and the classes are the level sets of `U - τ V`. -/
theorem core {α : Type*} [DecidableEq α] (P : Finset α) (U V : α → ℝ)
    (inj : ∀ p ∈ P, ∀ q ∈ P, U p = U q → V p = V q → p = q)
    (T : Finset ℝ) (hP : P.card = T.card + 1) (hT : 3 ≤ T.card)
    (F : ℝ → α → Finset α)
    (hF : ∀ τ p, F τ p = P.filter fun q => U q - τ * V q = U p - τ * V p)
    (small : ∀ τ ∈ T, ∀ p ∈ P, (F τ p).card ≤ 2) :
    2 * (T.card / 2) ≤ ∑ τ ∈ T, (P.filter fun p => (F τ p).card = 1).card := by
  have self : ∀ τ, ∀ p ∈ P, p ∈ F τ p := by
    intro τ p hp
    rw [hF]
    exact mem_filter.mpr ⟨hp, rfl⟩
  have one_or_two : ∀ τ ∈ T, ∀ p ∈ P, (F τ p).card = 1 ∨ (F τ p).card = 2 := by
    intro τ hτ p hp
    have h1 : 0 < (F τ p).card := card_pos.mpr ⟨p, self τ p hp⟩
    have h2 := small τ hτ p hp
    omega
  have split : ∀ τ ∈ T, (P.filter fun p => (F τ p).card = 1).card
      + (P.filter fun p => (F τ p).card = 2).card = P.card := by
    intro τ hτ
    rw [← card_union_of_disjoint, ← filter_or, filter_true_of_mem (one_or_two τ hτ)]
    rw [disjoint_filter]
    intro p _ h1 h2
    omega
  have even : ∀ τ ∈ T, 2 ∣ (P.filter fun p => (F τ p).card = 2).card := by
    intro τ _
    rw [card_eq_sum_card_image (fun p => U p - τ * V p)]
    apply dvd_sum
    intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
    have hp' := mem_filter.mp hp
    have h : ((P.filter fun p => (F τ p).card = 2).filter
        fun q => U q - τ * V q = U p - τ * V p) = F τ p := by
      ext q
      constructor
      · intro hq
        obtain ⟨hqD, he⟩ := mem_filter.mp hq
        rw [hF]
        exact mem_filter.mpr ⟨(mem_filter.mp hqD).1, he⟩
      · intro hq
        rw [hF] at hq
        obtain ⟨hqP, he⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hqP, ?_⟩, he⟩
        have same : F τ q = F τ p := by rw [hF, hF, he]
        rw [same]
        exact hp'.2
    rw [h, hp'.2]
  rcases Nat.even_or_odd T.card with hev | hodd
  · have h1 : ∀ τ ∈ T, 1 ≤ (P.filter fun p => (F τ p).card = 1).card := by
      intro τ hτ
      have a := split τ hτ
      have b := even τ hτ
      obtain ⟨k, hk⟩ := hev
      omega
    have h := card_nsmul_le_sum T _ 1 h1
    rw [smul_eq_mul, mul_one] at h
    omega
  · set Z := T.filter fun τ => (P.filter fun p => (F τ p).card = 1).card = 0 with hZ
    have two : ∀ τ ∈ T \ Z, 2 ≤ (P.filter fun p => (F τ p).card = 1).card := by
      intro τ hτ
      obtain ⟨hτT, hτZ⟩ := mem_sdiff.mp hτ
      have hne : (P.filter fun p => (F τ p).card = 1).card ≠ 0 :=
        fun h => hτZ (mem_filter.mpr ⟨hτT, h⟩)
      have a := split τ hτT
      have b := even τ hτT
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum : (T \ Z).card * 2 ≤ ∑ τ ∈ T, (P.filter fun p => (F τ p).card = 1).card := by
      have h := card_nsmul_le_sum (T \ Z) _ 2 two
      rw [smul_eq_mul] at h
      exact le_trans h (sum_le_sum_of_subset sdiff_subset)
    have hZT : Z ⊆ T := filter_subset _ _
    have hcard := card_sdiff_add_card_eq_card hZT
    suffices key : 2 * Z.card ≤ P.card by
      obtain ⟨k, hk⟩ := hodd
      omega
    have all_two : ∀ τ ∈ Z, ∀ p ∈ P, (F τ p).card = 2 := by
      intro τ hτ p hp
      obtain ⟨hτT, h0⟩ := mem_filter.mp hτ
      rcases one_or_two τ hτT p hp with h | h
      · have m : p ∈ P.filter fun p => (F τ p).card = 1 := mem_filter.mpr ⟨hp, h⟩
        rw [card_eq_zero.mp h0] at m
        exact absurd m (notMem_empty p)
      · exact h
    -- the supporting pair of the outer points for the direction `i.1` on the side `i.2`
    let face : ℝ × ℝ → Finset α := fun i =>
      P.filter fun p => ∀ z ∈ P, i.2 * (U z - i.1 * V z) ≤ i.2 * (U p - i.1 * V p)
    let I := Z ×ˢ ({1, -1} : Finset ℝ)
    have sign : ∀ i ∈ I, i.1 ∈ Z ∧ i.2 ≠ 0 := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_product.mp hi
      refine ⟨h1, ?_⟩
      rcases mem_insert.mp h2 with h | h
      · rw [h]; norm_num
      · rw [mem_singleton.mp h]; norm_num
    have face_eq : ∀ i ∈ I, ∀ p ∈ face i, face i = F i.1 p := by
      intro i hi p hp
      obtain ⟨hpP, hmax⟩ := mem_filter.mp hp
      ext q
      rw [hF]
      constructor
      · intro hq
        obtain ⟨hqP, hqmax⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨hqP, ?_⟩
        exact mul_left_cancel₀ (sign i hi).2 (le_antisymm (hmax q hqP) (hqmax p hpP))
      · intro hq
        obtain ⟨hqP, he⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨hqP, fun z hz => ?_⟩
        rw [he]
        exact hmax z hz
    have Pne : P.Nonempty := card_pos.mp (by omega)
    have face_two : ∀ i ∈ I, (face i).card = 2 := by
      intro i hi
      obtain ⟨p, hpP, hmax⟩ := P.exists_max_image (fun p => i.2 * (U p - i.1 * V p)) Pne
      have hp : p ∈ face i := mem_filter.mpr ⟨hpP, hmax⟩
      rw [face_eq i hi p hp]
      exact all_two _ (sign i hi).1 p hpP
    have face_inj : Set.InjOn face I := by
      intro i hi j hj h
      have hi' : i ∈ I := hi
      have hj' : j ∈ I := hj
      obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp (face_two i hi')
      have hpi : p ∈ face i := by rw [he]; exact mem_insert_self _ _
      have hqi : q ∈ face i := by rw [he]; exact mem_insert_of_mem (mem_singleton_self _)
      have hpj : p ∈ face j := h ▸ hpi
      have hqj : q ∈ face j := h ▸ hqi
      have hpP : p ∈ P := (mem_filter.mp hpi).1
      have hqP : q ∈ P := (mem_filter.mp hqi).1
      have e1 : U q - i.1 * V q = U p - i.1 * V p := by
        have m := hqi
        rw [face_eq i hi' p hpi, hF] at m
        exact (mem_filter.mp m).2
      have e2 : U q - j.1 * V q = U p - j.1 * V p := by
        have m := hqj
        rw [face_eq j hj' p hpj, hF] at m
        exact (mem_filter.mp m).2
      have h1 : i.1 = j.1 := by
        by_contra hne
        have hV : V q = V p := by
          have z : (i.1 - j.1) * (V q - V p) = 0 := by linear_combination e2 - e1
          have := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne)
          linarith
        have hU : U q = U p := by
          rw [hV] at e1
          linarith
        exact hpq (inj q hqP p hpP hU hV).symm
      have h2 : i.2 = j.2 := by
        by_contra hne
        have hopp : j.2 = -i.2 := by
          have a := (mem_product.mp hi').2
          have b := (mem_product.mp hj').2
          rw [mem_insert, mem_singleton] at a b
          rcases a with a | a <;> rcases b with b | b
          · exact absurd (a.trans b.symm) hne
          · rw [a, b]
          · rw [a, b, neg_neg]
          · exact absurd (a.trans b.symm) hne
        have all : P ⊆ F i.1 p := by
          intro z hz
          have u := (mem_filter.mp hpi).2 z hz
          have v := (mem_filter.mp hpj).2 z hz
          rw [← h1, hopp] at v
          rw [hF]
          refine mem_filter.mpr ⟨hz, mul_left_cancel₀ (sign i hi').2 (le_antisymm u ?_)⟩
          linarith
        have c1 := card_le_card all
        have c2 := small i.1 (mem_filter.mp (sign i hi').1).1 p hpP
        omega
      exact Prod.ext h1 h2
    let J := I.image face
    have Jcard : J.card = Z.card * 2 := by
      have pair : ({1, -1} : Finset ℝ).card = 2 := card_pair (by norm_num)
      rw [card_image_of_injOn face_inj, card_product, pair]
    have Jmem : ∀ E ∈ J, E.card = 2 ∧ E ⊆ P := by
      intro E hE
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      exact ⟨face_two i hi, filter_subset _ _⟩
    have degree : ∀ p ∈ P, (J.filter fun E => p ∈ E).card ≤ 2 := by
      intro p hp
      by_contra hlt
      obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := two_lt_card.mp (not_le.mp hlt)
      have data : ∀ E ∈ J.filter (fun E => p ∈ E), ∃ q ∈ P, q ≠ p ∧ E = {p, q} ∧
          ∃ τ σ : ℝ, σ ≠ 0 ∧ σ * ((U q - U p) - τ * (V q - V p)) = 0 ∧
            ∀ z ∈ P, z ∉ E → σ * ((U z - U p) - τ * (V z - V p)) < 0 := by
        intro E hE
        obtain ⟨hEJ, hpE⟩ := mem_filter.mp hE
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hEJ
        have other : ∃ q, q ≠ p ∧ face i = {p, q} := by
          obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp (face_two i hi)
          have m : p ∈ ({x, y} : Finset α) := he ▸ hpE
          rcases mem_insert.mp m with h | h
          · exact ⟨y, h ▸ hxy.symm, by rw [he, h]⟩
          · rw [mem_singleton] at h
            exact ⟨x, h ▸ hxy, by rw [he, h, pair_comm]⟩
        obtain ⟨q, hqp, hq⟩ := other
        have hqf : q ∈ face i := by rw [hq]; exact mem_insert_of_mem (mem_singleton_self _)
        obtain ⟨hqP, hqmax⟩ := mem_filter.mp hqf
        have hpmax := (mem_filter.mp hpE).2
        have heq : i.2 * (U q - i.1 * V q) = i.2 * (U p - i.1 * V p) :=
          le_antisymm (hpmax q hqP) (hqmax p hp)
        refine ⟨q, hqP, hqp, hq, i.1, i.2, (sign i hi).2, by linear_combination heq,
          fun z hz hzE => ?_⟩
        have strict : i.2 * (U z - i.1 * V z) < i.2 * (U p - i.1 * V p) := by
          refine lt_of_le_of_ne (hpmax z hz) fun h => hzE ?_
          refine mem_filter.mpr ⟨hz, fun w hw => ?_⟩
          rw [h]
          exact hpmax w hw
        linarith
      obtain ⟨q₁, P1, n1, e1, τ₁, σ₁, s1, z1, lt1⟩ := data A hA
      obtain ⟨q₂, P2, n2, e2, τ₂, σ₂, s2, z2, lt2⟩ := data B hB
      obtain ⟨q₃, P3, n3, e3, τ₃, σ₃, s3, z3, lt3⟩ := data C hC
      have q12 : q₁ ≠ q₂ := fun h => hAB (by rw [e1, e2, h])
      have q13 : q₁ ≠ q₃ := fun h => hAC (by rw [e1, e3, h])
      have q23 : q₂ ≠ q₃ := fun h => hBC (by rw [e2, e3, h])
      have out : ∀ (E : Finset α) (q r : α), E = {p, q} → r ≠ p → r ≠ q → r ∉ E := by
        intro E q r he h1 h2 m
        rw [he, mem_insert, mem_singleton] at m
        exact m.elim h1 h2
      have vne : ∀ q ∈ P, q ≠ p → U q - U p ≠ 0 ∨ V q - V p ≠ 0 := by
        intro q hq hne
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hne (inj q hq p hp (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
      have a := side s1 z1 (vne q₁ P1 n1) (lt1 q₂ P2 (out A q₁ q₂ e1 n2 q12.symm))
        (lt1 q₃ P3 (out A q₁ q₃ e1 n3 q13.symm))
      have b := side s2 z2 (vne q₂ P2 n2) (lt2 q₁ P1 (out B q₂ q₁ e2 n1 q12))
        (lt2 q₃ P3 (out B q₂ q₃ e2 n3 q23.symm))
      have c := side s3 z3 (vne q₃ P3 n3) (lt3 q₁ P1 (out C q₃ q₁ e3 n1 q13))
        (lt3 q₂ P2 (out C q₃ q₂ e3 n2 q23))
      refine absurd (mul_pos (mul_pos a b) c) (not_lt.mpr ?_)
      refine le_of_eq_of_le (b := -((((U q₁ - U p) * (V q₂ - V p) - (V q₁ - V p) * (U q₂ - U p))
        * ((U q₁ - U p) * (V q₃ - V p) - (V q₁ - V p) * (U q₃ - U p))
        * ((U q₂ - U p) * (V q₃ - V p) - (V q₂ - V p) * (U q₃ - U p))) ^ 2)) (by ring) ?_
      exact neg_nonpos.mpr (sq_nonneg _)
    have count : ∑ E ∈ J, E.card = ∑ p ∈ P, (J.filter fun E => p ∈ E).card := by
      have h1 : ∀ E ∈ J, E.card = ∑ p ∈ P, if p ∈ E then 1 else 0 := by
        intro E hE
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (Jmem E hE).2]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun p _ => (card_filter _ _).symm
    have lhs : ∑ E ∈ J, E.card = J.card * 2 := by
      rw [sum_congr rfl fun E hE => (Jmem E hE).1, sum_const, smul_eq_mul]
    have rhs := sum_le_card_nsmul P _ 2 degree
    rw [← count, lhs, smul_eq_mul, Jcard] at rhs
    omega

/-- Signed height above the line through `a` and `b` (up to the factor `‖b - a‖`). -/
noncomputable def lam (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

/-- Position along the line through `a` and `b` (up to the factor `‖b - a‖`). -/
noncomputable def mu (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 0 - a 0) + (b 1 - a 1) * (p 1 - a 1)

lemma line_apply (x p : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap x p r : ℝ²) i = r * (p i - x i) + x i := by
  simp [AffineMap.lineMap_apply]

lemma lam_line (a b x p : ℝ²) (r : ℝ) :
    lam a b (AffineMap.lineMap x p r) = r * (lam a b p - lam a b x) + lam a b x := by
  simp only [lam, line_apply]
  ring

lemma mu_line (a b x p : ℝ²) (r : ℝ) :
    mu a b (AffineMap.lineMap x p r) = r * (mu a b p - mu a b x) + mu a b x := by
  simp only [mu, line_apply]
  ring

lemma norm_ne {a b : ℝ²} (hab : a ≠ b) : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
  intro h
  have h0 : (b 0 - a 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  have h1 : (b 1 - a 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  have k0 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)
  have k1 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  apply hab
  ext i
  fin_cases i
  · exact k0.symm
  · exact k1.symm

lemma coords {a b p q : ℝ²} (hab : a ≠ b) (h1 : mu a b p = mu a b q)
    (h2 : lam a b p = lam a b q) : p = q := by
  have N := norm_ne hab
  simp only [mu] at h1
  simp only [lam] at h2
  have k0 : ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * (p 0 - q 0) = 0 := by
    linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h2
  have k1 : ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * (p 1 - q 1) = 0 := by
    linear_combination (b 1 - a 1) * h1 + (b 0 - a 0) * h2
  have e0 := sub_eq_zero.mp ((mul_eq_zero.mp k0).resolve_left N)
  have e1 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left N)
  ext i
  fin_cases i
  · exact e0
  · exact e1

lemma on_line {a b : ℝ²} (hab : a ≠ b) (p : ℝ²) : p ∈ line[ℝ, a, b] ↔ lam a b p = 0 := by
  have la : lam a b a = 0 := by simp [lam]
  have lb : lam a b b = 0 := by simp only [lam]; ring
  have ma : mu a b a = 0 := by simp [mu]
  have mb : mu a b b ≠ 0 := by
    have e : mu a b b = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by simp only [mu]; ring
    rw [e]
    exact norm_ne hab
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lam_line, la, lb]
    ring
  · intro h
    refine ⟨mu a b p / mu a b b, coords hab ?_ ?_⟩
    · rw [mu_line, ma, sub_zero, add_zero, div_mul_cancel₀ _ mb]
    · rw [lam_line, la, lb, h]
      ring

lemma through {a b x p : ℝ²} (hab : a ≠ b) (q : ℝ²) (hx : lam a b x = 0)
    (hp : lam a b p ≠ 0) : q ∈ line[ℝ, x, p] ↔
      (mu a b q - mu a b x) * lam a b p = (mu a b p - mu a b x) * lam a b q := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lam_line, mu_line, hx]
    ring
  · intro h
    refine ⟨lam a b q / lam a b p, coords hab ?_ ?_⟩
    · have e : lam a b q / lam a b p * (mu a b p - mu a b x) = mu a b q - mu a b x := by
        rw [div_mul_eq_mul_div, div_eq_iff hp]
        linear_combination -h
      rw [mu_line, e]
      ring
    · rw [lam_line, hx, sub_zero, add_zero, div_mul_cancel₀ _ hp]

lemma same_line {x p q z : ℝ²} (hpq : p ≠ q) (hq : q ∈ line[ℝ, x, p])
    (hz : z ∈ line[ℝ, x, p]) : z ∈ line[ℝ, p, q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq hz ⊢
  obtain ⟨r, hr⟩ := hq
  obtain ⟨t, ht⟩ := hz
  have hr1 : r - 1 ≠ 0 := by
    intro h
    have h1 : r = 1 := by linarith
    rw [h1, AffineMap.lineMap_apply_one] at hr
    exact hpq hr
  refine ⟨(t - 1) / (r - 1), ?_⟩
  ext i
  rw [line_apply, ← hr, ← ht, line_apply, line_apply]
  have e : r * (p i - x i) + x i - p i = (r - 1) * (p i - x i) := by ring
  rw [e, ← mul_assoc, div_mul_cancel₀ _ hr1]
  ring

end ParityHull

open Finset EuclideanGeometry ParityHull
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1.H2 := by
  intro s a b h7 _ hsize hfree
  set X := s.filter (· ∈ line[ℝ, a, b]) with hX
  set P := s.filter (fun z => z ∉ line[ℝ, a, b]) with hP
  have total : X.card + P.card = s.card := card_filter_add_card_filter_not _
  have hab : a ≠ b := by
    intro h
    have sub : X ⊆ {a} := by
      intro z hz
      have m := (mem_filter.mp hz).2
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at m
      obtain ⟨r, hr⟩ := m
      rw [← h, AffineMap.lineMap_same_apply] at hr
      exact mem_singleton.mpr hr.symm
    have c := card_le_card sub
    rw [card_singleton] at c
    omega
  have lamX : ∀ x ∈ X, lam a b x = 0 := fun x hx => (on_line hab x).mp (mem_filter.mp hx).2
  have lamP : ∀ p ∈ P, lam a b p ≠ 0 :=
    fun p hp h => (mem_filter.mp hp).2 ((on_line hab p).mpr h)
  have muX : Set.InjOn (mu a b) X := fun x hx y hy h =>
    coords hab h (by rw [lamX x hx, lamX y hy])
  let U : ℝ² → ℝ := fun p => mu a b p / lam a b p
  let V : ℝ² → ℝ := fun p => 1 / lam a b p
  let F : ℝ → ℝ² → Finset ℝ² := fun τ p => P.filter fun q => U q - τ * V q = U p - τ * V p
  have key : ∀ x ∈ X, ∀ p ∈ P, ∀ q ∈ P,
      (U q - mu a b x * V q = U p - mu a b x * V p ↔ q ∈ line[ℝ, x, p]) := by
    intro x hx p hp q hq
    rw [through hab q (lamX x hx) (lamP p hp)]
    have e : ∀ z, U z - mu a b x * V z = (mu a b z - mu a b x) / lam a b z := by
      intro z
      simp only [U, V]
      ring
    rw [e, e, div_eq_div_iff (lamP q hq) (lamP p hp)]
  have inj : ∀ p ∈ P, ∀ q ∈ P, U p = U q → V p = V q → p = q := by
    intro p hp q hq hu hv
    have hl : lam a b p = lam a b q := by simpa [V] using hv
    have hm : mu a b p = mu a b q := by
      have d : mu a b p / lam a b p = mu a b q / lam a b q := hu
      rw [hl] at d
      exact (div_left_inj' (lamP q hq)).mp d
    exact coords hab hm hl
  have Tcard : (X.image (mu a b)).card = X.card := card_image_of_injOn muX
  have Pcard : P.card = (X.image (mu a b)).card + 1 := by omega
  have small : ∀ τ ∈ X.image (mu a b), ∀ p ∈ P, (F τ p).card ≤ 2 := by
    intro τ hτ p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hτ
    by_contra hlt
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne (s := F (mu a b x) p) (by omega) p
    have hqF := mem_filter.mp hq
    have hqline := (key x hx p hp q hqF.1).mp hqF.2
    have sub : F (mu a b x) p ⊆ s.filter (fun z => z ∉ line[ℝ, a, b] ∧ z ∈ line[ℝ, p, q]) := by
      intro z hz
      have hzF := mem_filter.mp hz
      have hzP := mem_filter.mp hzF.1
      exact mem_filter.mpr ⟨hzP.1, hzP.2,
        same_line hqp.symm hqline ((key x hx p hp z hzF.1).mp hzF.2)⟩
    have c := card_le_card sub
    have d := hfree p q (mem_filter.mp hp).1 (mem_filter.mp hp).2 (mem_filter.mp hqF.1).1
      (mem_filter.mp hqF.1).2 hqp.symm
    exact hlt (le_trans c (by convert d))
  have main := core P U V inj (X.image (mu a b)) Pcard (by omega) F (fun _ _ => rfl) small
  rw [Tcard, sum_image muX] at main
  have quarter : s.card / 4 = X.card / 2 := by omega
  rw [quarter]
  refine le_trans main ?_
  set S := (X ×ˢ P).filter fun xp => (F (mu a b xp.1) xp.2).card = 1 with hS
  have Scard : S.card = ∑ x ∈ X, (P.filter fun p => (F (mu a b x) p).card = 1).card := by
    rw [hS, card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  rw [← Scard]
  have on : ∀ xp ∈ S, s.filter (fun z => z ∈ line[ℝ, xp.1, xp.2]) = {xp.1, xp.2} := by
    rintro ⟨x, p⟩ hxp
    obtain ⟨hmem, hone⟩ := mem_filter.mp hxp
    obtain ⟨hx, hp⟩ := mem_product.mp hmem
    change x ∈ X at hx
    change p ∈ P at hp
    change (F (mu a b x) p).card = 1 at hone
    change s.filter (fun z => z ∈ line[ℝ, x, p]) = {x, p}
    ext z
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hzs, hz⟩
      by_cases hzL : z ∈ line[ℝ, a, b]
      · left
        have h0 := (on_line hab z).mp hzL
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
        obtain ⟨r, hr⟩ := hz
        rw [← hr, lam_line, lamX x hx, sub_zero, add_zero] at h0
        have r0 : r = 0 := (mul_eq_zero.mp h0).resolve_right (lamP p hp)
        rw [← hr, r0, AffineMap.lineMap_apply_zero]
      · right
        have hzP : z ∈ P := mem_filter.mpr ⟨hzs, hzL⟩
        have hzF : z ∈ F (mu a b x) p := mem_filter.mpr ⟨hzP, (key x hx p hp z hzP).mpr hz⟩
        have hpF : p ∈ F (mu a b x) p := mem_filter.mpr ⟨hp, rfl⟩
        exact card_le_one.mp hone.le z hzF p hpF
    · rintro (h | h)
      · rw [h]
        exact ⟨(mem_filter.mp hx).1, left_mem_affineSpan_pair ℝ _ _⟩
      · rw [h]
        exact ⟨(mem_filter.mp hp).1, right_mem_affineSpan_pair ℝ _ _⟩
  apply card_le_card_of_injOn (fun xp => line[ℝ, xp.1, xp.2])
  · rintro ⟨x, p⟩ hxp
    have hxp' : (x, p) ∈ S := hxp
    obtain ⟨hx, hp⟩ := mem_product.mp (mem_filter.mp hxp').1
    change x ∈ X at hx
    change p ∈ P at hp
    have hne : x ≠ p := fun h => (mem_filter.mp hp).2 (h ▸ (mem_filter.mp hx).2)
    refine mem_filter.mpr ⟨mem_ordinaryLines.mpr
      ⟨⟨x, (mem_filter.mp hx).1, p, (mem_filter.mp hp).1, hne, rfl⟩, ?_⟩,
      x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, left_mem_affineSpan_pair ℝ _ _⟩
    have e := congrArg Finset.card (on _ hxp')
    rw [card_pair hne] at e
    convert e
  · rintro ⟨x, p⟩ h1 ⟨y, q⟩ h2 heq
    have h1' : (x, p) ∈ S := h1
    have h2' : (y, q) ∈ S := h2
    change line[ℝ, x, p] = line[ℝ, y, q] at heq
    have same : ({x, p} : Finset ℝ²) = {y, q} := by
      have u : s.filter (fun z => z ∈ line[ℝ, x, p]) = {x, p} := on _ h1'
      have v : s.filter (fun z => z ∈ line[ℝ, y, q]) = {y, q} := on _ h2'
      rw [← u, ← v, heq]
    obtain ⟨hx, hp⟩ := mem_product.mp (mem_filter.mp h1').1
    obtain ⟨hy, hq⟩ := mem_product.mp (mem_filter.mp h2').1
    change x ∈ X at hx
    change p ∈ P at hp
    change y ∈ X at hy
    change q ∈ P at hq
    have my : y ∈ ({x, p} : Finset ℝ²) := by rw [same]; exact mem_insert_self _ _
    have mq : q ∈ ({x, p} : Finset ℝ²) := by
      rw [same]; exact mem_insert_of_mem (mem_singleton_self _)
    have e1 : y = x := by
      rcases mem_insert.mp my with h | h
      · exact h
      · rw [mem_singleton] at h
        exact absurd (h ▸ (mem_filter.mp hy).2) (mem_filter.mp hp).2
    have e2 : q = p := by
      rcases mem_insert.mp mq with h | h
      · exact absurd (h.symm ▸ (mem_filter.mp hx).2) (mem_filter.mp hq).2
      · exact mem_singleton.mp h
    rw [e1, e2]
