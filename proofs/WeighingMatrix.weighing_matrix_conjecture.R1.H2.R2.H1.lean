import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2
import Mathlib

/-!
# Skew weighing matrices of order 24 for every weight below 24

The reduction provides `evenLift` and `oddLift`: a skew `W(n, j)` gives skew `W(2n, 2j)` and
`W(2n, 2j + 1)`. So it suffices to have a skew `W(12, j)` for each `j < 12`. Explicit matrices
are given for every `j < 12` except `j = 7`. Most come from a Goethals-Seidel array of
circulants of order 3. The weights `14` and `15` are then filled in directly in order 24:
`W(24, 14)` from a Goethals-Seidel array of circulants of order 6, and `W(24, 15)` as the
Kronecker product of the skew conference matrix of order 4 with the symmetric Paley
conference matrix of order 6. Each matrix is checked by the kernel.
-/

namespace OMA.SkewWeighingSeeds

open WeighingMatrix Matrix

def s12_0 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem s12_0_ok : IsWeighingMatrix 0 s12_0 ∧ s12_0.transpose = -s12_0 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_0 p.1 p.2 = -1 ∨ s12_0 p.1 p.2 = 0 ∨ s12_0 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_0 * s12_0.transpose) p.1 p.2 = ((0 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_0.transpose p.1 p.2 = (-s12_0) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_1 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

theorem s12_1_ok : IsWeighingMatrix 1 s12_1 ∧ s12_1.transpose = -s12_1 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_1 p.1 p.2 = -1 ∨ s12_1 p.1 p.2 = 0 ∨ s12_1 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_1 * s12_1.transpose) p.1 p.2 = ((1 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_1.transpose p.1 p.2 = (-s12_1) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0]

theorem s12_2_ok : IsWeighingMatrix 2 s12_2 ∧ s12_2.transpose = -s12_2 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_2 p.1 p.2 = -1 ∨ s12_2 p.1 p.2 = 0 ∨ s12_2 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_2 * s12_2.transpose) p.1 p.2 = ((2 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_2.transpose p.1 p.2 = (-s12_2) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_3 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1;
    0, 0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1;
    0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0;
    1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1;
    0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0;
    1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0;
    1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0]

theorem s12_3_ok : IsWeighingMatrix 3 s12_3 ∧ s12_3.transpose = -s12_3 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_3 p.1 p.2 = -1 ∨ s12_3 p.1 p.2 = 0 ∨ s12_3 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_3 * s12_3.transpose) p.1 p.2 = ((3 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_3.transpose p.1 p.2 = (-s12_3) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_4 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0;
    1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0;
    -1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0;
    1, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, -1;
    0, 0, 0, 0, 0, 0, -1, 1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 1, 0]

theorem s12_4_ok : IsWeighingMatrix 4 s12_4 ∧ s12_4.transpose = -s12_4 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_4 p.1 p.2 = -1 ∨ s12_4 p.1 p.2 = 0 ∨ s12_4 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_4 * s12_4.transpose) p.1 p.2 = ((4 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_4.transpose p.1 p.2 = (-s12_4) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_5 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, 0, -1, -1, 0, 0, -1, 0, 0, 0;
    1, 0, -1, -1, -1, 0, 0, -1, 0, 0, 0, 0;
    -1, 1, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0;
    0, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1;
    1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0;
    1, 0, 1, -1, 1, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, -1, 1, -1, 0, -1;
    0, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, -1;
    1, 0, 0, 0, 0, 0, -1, 1, 0, -1, -1, 0;
    0, 0, 0, 0, 0, -1, 1, 0, 1, 0, -1, 1;
    0, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, -1;
    0, 0, 0, -1, 0, 0, 1, 1, 0, -1, 1, 0]

theorem s12_5_ok : IsWeighingMatrix 5 s12_5 ∧ s12_5.transpose = -s12_5 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_5 p.1 p.2 = -1 ∨ s12_5 p.1 p.2 = 0 ∨ s12_5 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_5 * s12_5.transpose) p.1 p.2 = ((5 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_5.transpose p.1 p.2 = (-s12_5) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_6 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, 0, -1, -1, 0, 0, -1, 0, 0, -1;
    1, 0, -1, -1, -1, 0, 0, -1, 0, 0, -1, 0;
    -1, 1, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0;
    0, 1, 1, 0, -1, 1, 0, 0, -1, 0, 0, 1;
    1, 1, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0;
    1, 0, 1, -1, 1, 0, -1, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 1, 0, -1, 1, -1, 0, -1;
    0, 1, 0, 0, 1, 0, 1, 0, -1, 0, -1, -1;
    1, 0, 0, 1, 0, 0, -1, 1, 0, -1, -1, 0;
    0, 0, 1, 0, 0, -1, 1, 0, 1, 0, -1, 1;
    0, 1, 0, 0, -1, 0, 0, 1, 1, 1, 0, -1;
    1, 0, 0, -1, 0, 0, 1, 1, 0, -1, 1, 0]

theorem s12_6_ok : IsWeighingMatrix 6 s12_6 ∧ s12_6.transpose = -s12_6 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_6 p.1 p.2 = -1 ∨ s12_6 p.1 p.2 = 0 ∨ s12_6 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_6 * s12_6.transpose) p.1 p.2 = ((6 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_6.transpose p.1 p.2 = (-s12_6) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_8 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, 0, -1, -1, 0, -1, -1, 1, 0, -1;
    1, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 1;
    -1, 1, 0, -1, 0, -1, -1, 0, -1, -1, 1, 0;
    0, 1, 1, 0, -1, 1, 0, 1, -1, 1, 0, 1;
    1, 1, 0, 1, 0, -1, 1, -1, 0, 0, 1, 1;
    1, 0, 1, -1, 1, 0, -1, 0, 1, 1, 1, 0;
    0, 1, 1, 0, -1, 1, 0, -1, 1, -1, 0, -1;
    1, 1, 0, -1, 1, 0, 1, 0, -1, 0, -1, -1;
    1, 0, 1, 1, 0, -1, -1, 1, 0, -1, -1, 0;
    -1, 0, 1, -1, 0, -1, 1, 0, 1, 0, -1, 1;
    0, 1, -1, 0, -1, -1, 0, 1, 1, 1, 0, -1;
    1, -1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0]

theorem s12_8_ok : IsWeighingMatrix 8 s12_8 ∧ s12_8.transpose = -s12_8 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_8 p.1 p.2 = -1 ∨ s12_8 p.1 p.2 = 0 ∨ s12_8 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_8 * s12_8.transpose) p.1 p.2 = ((8 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_8.transpose p.1 p.2 = (-s12_8) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_9 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, -1, -1, -1, 1, 0, -1, 1, 0, -1;
    1, 0, -1, -1, -1, -1, 0, -1, 1, 0, -1, 1;
    -1, 1, 0, -1, -1, -1, -1, 1, 0, -1, 1, 0;
    1, 1, 1, 0, -1, 1, 0, 1, -1, 0, -1, 1;
    1, 1, 1, 1, 0, -1, 1, -1, 0, -1, 1, 0;
    1, 1, 1, -1, 1, 0, -1, 0, 1, 1, 0, -1;
    -1, 0, 1, 0, -1, 1, 0, -1, 1, -1, -1, -1;
    0, 1, -1, -1, 1, 0, 1, 0, -1, -1, -1, -1;
    1, -1, 0, 1, 0, -1, -1, 1, 0, -1, -1, -1;
    -1, 0, 1, 0, 1, -1, 1, 1, 1, 0, -1, 1;
    0, 1, -1, 1, -1, 0, 1, 1, 1, 1, 0, -1;
    1, -1, 0, -1, 0, 1, 1, 1, 1, -1, 1, 0]

theorem s12_9_ok : IsWeighingMatrix 9 s12_9 ∧ s12_9.transpose = -s12_9 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_9 p.1 p.2 = -1 ∨ s12_9 p.1 p.2 = 0 ∨ s12_9 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_9 * s12_9.transpose) p.1 p.2 = ((9 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_9.transpose p.1 p.2 = (-s12_9) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_10 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, -1, -1, -1, 1, -1, -1, 1, 0, -1;
    1, 0, -1, -1, -1, -1, -1, -1, 1, 0, -1, 1;
    -1, 1, 0, -1, -1, -1, -1, 1, -1, -1, 1, 0;
    1, 1, 1, 0, -1, 1, 0, 1, -1, 1, -1, 1;
    1, 1, 1, 1, 0, -1, 1, -1, 0, -1, 1, 1;
    1, 1, 1, -1, 1, 0, -1, 0, 1, 1, 1, -1;
    -1, 1, 1, 0, -1, 1, 0, -1, 1, -1, -1, -1;
    1, 1, -1, -1, 1, 0, 1, 0, -1, -1, -1, -1;
    1, -1, 1, 1, 0, -1, -1, 1, 0, -1, -1, -1;
    -1, 0, 1, -1, 1, -1, 1, 1, 1, 0, -1, 1;
    0, 1, -1, 1, -1, -1, 1, 1, 1, 1, 0, -1;
    1, -1, 0, -1, -1, 1, 1, 1, 1, -1, 1, 0]

theorem s12_10_ok : IsWeighingMatrix 10 s12_10 ∧ s12_10.transpose = -s12_10 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_10 p.1 p.2 = -1 ∨ s12_10 p.1 p.2 = 0 ∨ s12_10 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_10 * s12_10.transpose) p.1 p.2 = ((10 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_10.transpose p.1 p.2 = (-s12_10) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s12_11 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1;
    1, 0, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1;
    -1, 1, 0, -1, -1, -1, -1, 1, -1, -1, 1, -1;
    1, 1, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1;
    1, 1, 1, 1, 0, -1, 1, -1, -1, -1, 1, 1;
    1, 1, 1, -1, 1, 0, -1, -1, 1, 1, 1, -1;
    -1, 1, 1, 1, -1, 1, 0, -1, 1, -1, -1, -1;
    1, 1, -1, -1, 1, 1, 1, 0, -1, -1, -1, -1;
    1, -1, 1, 1, 1, -1, -1, 1, 0, -1, -1, -1;
    -1, 1, 1, -1, 1, -1, 1, 1, 1, 0, -1, 1;
    1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 0, -1;
    1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 0]

theorem s12_11_ok : IsWeighingMatrix 11 s12_11 ∧ s12_11.transpose = -s12_11 := by
  have h1 : ∀ p : Fin 12 × Fin 12, s12_11 p.1 p.2 = -1 ∨ s12_11 p.1 p.2 = 0 ∨ s12_11 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 12 × Fin 12, (s12_11 * s12_11.transpose) p.1 p.2 = ((11 : ℕ) : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 12 × Fin 12, s12_11.transpose p.1 p.2 = (-s12_11) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s24_14 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, -1, -1, 0, 1, 1, 1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 0, -1;
    1, 0, -1, -1, 0, 1, -1, -1, 0, -1, -1, 1, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, -1, 1;
    1, 1, 0, -1, -1, 0, -1, 0, -1, -1, 1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1;
    0, 1, 1, 0, -1, -1, 0, -1, -1, 1, -1, -1, -1, 0, -1, 0, 0, 0, 0, 0, -1, 1, -1, 0;
    -1, 0, 1, 1, 0, -1, -1, -1, 1, -1, -1, 0, 0, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0;
    -1, -1, 0, 1, 1, 0, -1, 1, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 1, -1, 0, 0, 0;
    -1, 1, 1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 1;
    1, 1, 0, 1, 1, -1, 1, 0, -1, -1, 0, 1, 0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 1, 0;
    1, 0, 1, 1, -1, 1, 1, 1, 0, -1, -1, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 1, 1, -1, 1, 1, 0, 1, 1, 0, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0;
    1, 1, -1, 1, 1, 0, -1, 0, 1, 1, 0, -1, 1, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0;
    1, -1, 1, 1, 0, 1, -1, -1, 0, 1, 1, 0, -1, 0, 0, 0, -1, 1, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, -1, -1, 0, 1, 1, -1, 0, -1, -1, 1, -1;
    0, 0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 1, 0, -1, -1, 0, 1, 0, -1, -1, 1, -1, -1;
    0, 1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, 1, 0, -1, -1, 0, -1, -1, 1, -1, -1, 0;
    1, 0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, 1, -1, -1, 0, -1;
    0, 1, 0, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 0, 1, 1, 0, -1, 1, -1, -1, 0, -1, -1;
    1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, -1, -1, -1, 0, 1, 1, 0, -1, -1, 0, -1, -1, 1;
    -1, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1, 1, 0, 1, 1, -1, 1, 0, -1, -1, 0, 1, 1;
    1, 0, 0, 0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 1, 1, -1, 1, 1, 1, 0, -1, -1, 0, 1;
    0, 0, 0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 1, 1, -1, 1, 1, 0, 1, 1, 0, -1, -1, 0;
    0, 0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 1, -1, 1, 1, 0, 1, 0, 1, 1, 0, -1, -1;
    0, 1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, -1, 1, 1, 0, 1, 1, -1, 0, 1, 1, 0, -1;
    1, -1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 1, 0, 1, 1, -1, -1, -1, 0, 1, 1, 0]

theorem s24_14_ok : IsWeighingMatrix 14 s24_14 ∧ s24_14.transpose = -s24_14 := by
  have h1 : ∀ p : Fin 24 × Fin 24, s24_14 p.1 p.2 = -1 ∨ s24_14 p.1 p.2 = 0 ∨ s24_14 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 24 × Fin 24, (s24_14 * s24_14.transpose) p.1 p.2 = ((14 : ℕ) : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 24 × Fin 24, s24_14.transpose p.1 p.2 = (-s24_14) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

def s24_15 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1;
    0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1;
    0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, 1, -1, 1, 0, 1, -1, 1, -1, 1, 0, 1, -1;
    0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 0;
    0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1;
    -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 1, -1;
    -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1, -1, -1, 0, -1, 1, 1;
    -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1;
    -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1, -1, 1, 1, -1, 0, -1;
    -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, -1, 0;
    0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1;
    -1, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 1;
    -1, -1, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, -1;
    -1, 1, -1, 0, -1, 1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 1, -1;
    -1, 1, 1, -1, 0, -1, -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 1;
    -1, -1, 1, 1, -1, 0, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 1, 0;
    0, -1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0;
    -1, 0, -1, 1, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0;
    -1, -1, 0, -1, 1, 1, 1, 1, 0, 1, -1, -1, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0;
    -1, 1, -1, 0, -1, 1, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0;
    -1, 1, 1, -1, 0, -1, 1, -1, -1, 1, 0, 1, -1, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0;
    -1, -1, 1, 1, -1, 0, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0]

theorem s24_15_ok : IsWeighingMatrix 15 s24_15 ∧ s24_15.transpose = -s24_15 := by
  have h1 : ∀ p : Fin 24 × Fin 24, s24_15 p.1 p.2 = -1 ∨ s24_15 p.1 p.2 = 0 ∨ s24_15 p.1 p.2 = 1 := by
    decide +kernel
  have h2 : ∀ p : Fin 24 × Fin 24, (s24_15 * s24_15.transpose) p.1 p.2 = ((15 : ℕ) : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) p.1 p.2 := by
    decide +kernel
  have h3 : ∀ p : Fin 24 × Fin 24, s24_15.transpose p.1 p.2 = (-s24_15) p.1 p.2 := by
    decide +kernel
  exact ⟨⟨fun i j => h1 (i, j), Matrix.ext fun i j => by simpa using h2 (i, j)⟩, Matrix.ext fun i j => h3 (i, j)⟩

theorem seed12 (j : ℕ) (hj : j < 12) (h7 : j ≠ 7) :
    ∃ A : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix j A ∧ A.transpose = -A := by
  interval_cases j
  · exact ⟨s12_0, s12_0_ok⟩
  · exact ⟨s12_1, s12_1_ok⟩
  · exact ⟨s12_2, s12_2_ok⟩
  · exact ⟨s12_3, s12_3_ok⟩
  · exact ⟨s12_4, s12_4_ok⟩
  · exact ⟨s12_5, s12_5_ok⟩
  · exact ⟨s12_6, s12_6_ok⟩
  · exact absurd rfl h7
  · exact ⟨s12_8, s12_8_ok⟩
  · exact ⟨s12_9, s12_9_ok⟩
  · exact ⟨s12_10, s12_10_ok⟩
  · exact ⟨s12_11, s12_11_ok⟩

end OMA.SkewWeighingSeeds

open OMA.SkewWeighingSeeds in
theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.H1 := by
  intro k hk
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · by_cases h7 : j = 7
    · subst h7
      exact ⟨s24_14, s24_14_ok⟩
    · exact OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.evenLift (seed12 j (by omega) h7)
  · by_cases h7 : j = 7
    · subst h7
      exact ⟨s24_15, s24_15_ok⟩
    · have h := OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R2.oddLift (seed12 j (by omega) h7)
      rw [show 2 * j + 1 = j + j + 1 by ring]
      exact h
