import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2
import Mathlib

/-!
For each k with 5 ≤ k ≤ 32, k ≠ 20, 24, an explicit known prime factor d of the Fermat number
F_k = 2^(2^k) + 1 is given (all of the form t * 2^(k+2) + 1, from the standard factor tables).
Divisibility is certified without computing F_k: 2^(2^j) mod d is obtained by j successive
squarings modulo d (sqIter), and d ∣ F_k follows from sqIter d k + 1 ≡ 0 (mod d), checked by the
kernel. Since d < 2^256 ≤ F_k for k ≥ 8 (and directly for k = 5, 6, 7), d is a proper divisor.
-/

namespace OMA.P_OeisA78680_conjecture_R1_H1_R2_H1

def sqIter (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | j + 1 => (sqIter d j) ^ 2 % d

lemma pow_two_pow_mod (d : ℕ) : ∀ j, 2 ^ 2 ^ j % d = sqIter d j := by
  intro j
  induction j with
  | zero => simp [sqIter]
  | succ j ih =>
    rw [sqIter, ← ih, ← Nat.pow_mod, pow_succ, pow_mul]

lemma fac (k d : ℕ) (hd : 2 ≤ d) (hlt : d < 2 ^ 256) (hk : 8 ≤ k ∨ d < 2 ^ 2 ^ k)
    (h : (sqIter d k + 1) % d = 0) :
    ∃ e : ℕ, 2 ≤ e ∧ e < Nat.fermatNumber k ∧ e ∣ Nat.fermatNumber k := by
  refine ⟨d, hd, ?_, ?_⟩
  · rw [Nat.fermatNumber]
    rcases hk with hk | hk
    · have h1 : 256 ≤ 2 ^ k :=
        le_trans (by norm_num : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) hk)
      have h2 : 2 ^ 256 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
      omega
    · omega
  · rw [Nat.fermatNumber]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_two_pow_mod, Nat.mod_eq_of_lt (show 1 < d by omega)]
    exact h

theorem sol : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 := by
  intro k h5 h33 h20 h24
  interval_cases k
  · exact fac 5 641 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · exact fac 6 274177 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · exact fac 7 59649589127497217 (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by decide +kernel)
  · exact fac 8 1238926361552897 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 9 2424833 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 10 45592577 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 11 319489 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 12 114689 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 13 2710954639361 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 14 116928085873074369829035993834596371340386703423373313 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 15 1214251009 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 16 825753601 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 17 31065037602817 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 18 13631489 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 19 70525124609 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact absurd rfl h20
  · exact fac 21 4485296422913 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 22 64658705994591851009055774868504577 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 23 167772161 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact absurd rfl h24
  · exact fac 25 25991531462657 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 26 76861124116481 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 27 151413703311361 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 28 1766730974551267606529 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 29 2405286912458753 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 30 640126220763137 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 31 46931635677864055013377 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)
  · exact fac 32 25409026523137 (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide +kernel)

end OMA.P_OeisA78680_conjecture_R1_H1_R2_H1

theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 :=
  OMA.P_OeisA78680_conjecture_R1_H1_R2_H1.sol
