import LatinRectangles.Residual
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Exact spectral identities for the centred incidence matrix
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The Gram matrix `Cᵀ C`. -/
noncomputable def centeredGram {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (centeredMatrix R)ᵀ * centeredMatrix R

theorem trace_centeredGram {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) :
    Matrix.trace (centeredGram R) = (k : ℝ) * (n - k) := by
  rw [Matrix.trace]
  simp only [centeredGram, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [← pow_two]
  rw [Finset.sum_comm]
  exact centeredMatrix_sq_sum hn R

/-- The matrix `Q = Cᵀ C / (n-k)²` from Section 6. -/
noncomputable def normalizedGram {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / ((n - k : ℕ) : ℝ) ^ 2) • centeredGram R

/-- The paper's exact first-trace identity `tr Q = k/(n-k)`. -/
theorem trace_normalizedGram {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    Matrix.trace (normalizedGram R) = (k : ℝ) / (n - k : ℕ) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  rw [normalizedGram, Matrix.trace_smul, trace_centeredGram hn]
  simp only [smul_eq_mul]
  rw [Nat.cast_sub hkn.le]
  field_simp [hd]

/-- The real codegree of two columns.  Since entries of `M` are zero or one,
this is the cardinality of their common used-symbol set. -/
noncomputable def codegree {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) : ℝ :=
  ∑ s, usedMatrix R a s * usedMatrix R b s

theorem codegree_symmetric {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) : codegree R a b = codegree R b a := by
  simp only [codegree]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem codegree_self {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :
    codegree R a a = k := by
  simp only [codegree]
  simp_rw [← pow_two, usedMatrix_entry_sq]
  exact usedMatrix_row_sum R a

theorem codegree_total {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :
    ∑ b, codegree R a b = (k : ℝ) ^ 2 := by
  simp only [codegree]
  rw [Finset.sum_comm]
  calc
    (∑ s, ∑ b, usedMatrix R a s * usedMatrix R b s) =
        ∑ s, usedMatrix R a s * (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, usedMatrix_column_sum]
    _ = (∑ s, usedMatrix R a s) * (k : ℝ) := by rw [Finset.sum_mul]
    _ = (k : ℝ) ^ 2 := by rw [usedMatrix_row_sum]; ring

theorem codegree_off_diagonal_sum {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a, codegree R a b = (k : ℝ) * (k - 1) := by
  have hsplit :
      (∑ b ∈ Finset.univ.erase a, codegree R a b) + codegree R a a =
        ∑ b, codegree R a b :=
    Finset.sum_erase_add _ (fun b ↦ codegree R a b) (Finset.mem_univ a)
  rw [codegree_total, codegree_self] at hsplit
  nlinarith

/-- Entrywise form of `C Cᵀ = M Mᵀ - (k²/n) J`. -/
theorem centered_codegree {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (a b : Fin n) :
    ∑ s, centeredMatrix R a s * centeredMatrix R b s =
      codegree R a b - (k : ℝ) ^ 2 / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [centeredMatrix_apply]
  calc
    (∑ s, (usedMatrix R a s - (k : ℝ) / n) *
        (usedMatrix R b s - (k : ℝ) / n)) =
      ∑ s, (usedMatrix R a s * usedMatrix R b s -
        ((k : ℝ) / n) * usedMatrix R a s -
        ((k : ℝ) / n) * usedMatrix R b s + ((k : ℝ) / n) ^ 2) := by
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = codegree R a b - ((k : ℝ) / n) * k -
        ((k : ℝ) / n) * k + (n : ℝ) * ((k : ℝ) / n) ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [usedMatrix_row_sum, usedMatrix_row_sum]
      simp [codegree]
    _ = codegree R a b - (k : ℝ) ^ 2 / n := by
      field_simp
      ring

theorem centered_mul_transpose_apply {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (a b : Fin n) :
    (centeredMatrix R * (centeredMatrix R)ᵀ) a b =
      codegree R a b - (k : ℝ) ^ 2 / n := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  exact centered_codegree hn R a b

/-- The other Gram matrix `C Cᵀ`. -/
noncomputable def centeredLeftGram {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeredMatrix R * (centeredMatrix R)ᵀ

theorem trace_gram_sq_cycle {k n : ℕ} (R : LatinRectangle k n) :
    Matrix.trace (centeredGram R * centeredGram R) =
      Matrix.trace (centeredLeftGram R * centeredLeftGram R) := by
  rw [centeredGram, centeredLeftGram]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- Equation (5.2): the fourth Schatten moment as a sum of squared centred
codegrees. -/
theorem trace_gram_sq_eq_codegrees {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) :
    Matrix.trace (centeredGram R * centeredGram R) =
      ∑ a, ∑ b, (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2 := by
  rw [trace_gram_sq_cycle R, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [show centeredLeftGram R a b = codegree R a b - (k : ℝ) ^ 2 / n by
    exact centered_mul_transpose_apply hn R a b]
  rw [show centeredLeftGram R b a = codegree R b a - (k : ℝ) ^ 2 / n by
    exact centered_mul_transpose_apply hn R b a]
  rw [codegree_symmetric R b a]
  ring

/-- The deterministic mean two-column codegree. -/
noncomputable def meanCodegree (k n : ℕ) : ℝ :=
  (k : ℝ) * (k - 1) / (n - 1)

theorem off_diagonal_centered_codegree_sum {k n : ℕ} (hn : 1 < n)
    (R : LatinRectangle k n) (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a, (codegree R a b - meanCodegree k n) = 0 := by
  have hdenNat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [Finset.sum_sub_distrib]
  rw [codegree_off_diagonal_sum]
  simp [meanCodegree, Finset.card_erase_of_mem (Finset.mem_univ a)]
  rw [Nat.cast_sub hn.le]
  norm_num
  field_simp [hden]
  ring

theorem off_diagonal_square_shift {k n : ℕ} (hn : 1 < n)
    (R : LatinRectangle k n) (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a,
        (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2 =
      (∑ b ∈ Finset.univ.erase a,
        (codegree R a b - meanCodegree k n) ^ 2) +
      (n - 1 : ℕ) * (meanCodegree k n - (k : ℝ) ^ 2 / n) ^ 2 := by
  have hzero := off_diagonal_centered_codegree_sum hn R a
  calc
    (∑ b ∈ Finset.univ.erase a,
        (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2) =
      ∑ b ∈ Finset.univ.erase a,
        ((codegree R a b - meanCodegree k n) ^ 2 +
          2 * (codegree R a b - meanCodegree k n) *
            (meanCodegree k n - (k : ℝ) ^ 2 / n) +
          (meanCodegree k n - (k : ℝ) ^ 2 / n) ^ 2) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = (∑ b ∈ Finset.univ.erase a,
          (codegree R a b - meanCodegree k n) ^ 2) +
        2 * (∑ b ∈ Finset.univ.erase a,
          (codegree R a b - meanCodegree k n)) *
            (meanCodegree k n - (k : ℝ) ^ 2 / n) +
        (n - 1 : ℕ) * (meanCodegree k n - (k : ℝ) ^ 2 / n) ^ 2 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_const]
      simp only [nsmul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin]
    _ = _ := by rw [hzero]; ring

/-- Lemma 5.1 of the paper: the exact codegree--spectral identity. -/
theorem trace_gram_sq_codegree_identity {k n : ℕ} (hn : 1 < n)
    (R : LatinRectangle k n) :
    Matrix.trace (centeredGram R * centeredGram R) =
      (∑ a, ∑ b ∈ Finset.univ.erase a,
        (codegree R a b - meanCodegree k n) ^ 2) +
      (k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 / ((n : ℝ) - 1) := by
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [trace_gram_sq_eq_codegrees hn0]
  calc
    (∑ a, ∑ b, (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2) =
      ∑ a, ((∑ b ∈ Finset.univ.erase a,
          (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2) +
        (codegree R a a - (k : ℝ) ^ 2 / n) ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Finset.sum_erase_add _
        (fun b ↦ (codegree R a b - (k : ℝ) ^ 2 / n) ^ 2)
        (Finset.mem_univ a)).symm
    _ = ∑ a, ((∑ b ∈ Finset.univ.erase a,
          (codegree R a b - meanCodegree k n) ^ 2) +
        (n - 1 : ℕ) * (meanCodegree k n - (k : ℝ) ^ 2 / n) ^ 2 +
        ((k : ℝ) - (k : ℝ) ^ 2 / n) ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [off_diagonal_square_shift hn R a, codegree_self]
    _ = (∑ a, ∑ b ∈ Finset.univ.erase a,
          (codegree R a b - meanCodegree k n) ^ 2) +
        (n : ℝ) * ((n - 1 : ℕ) *
          (meanCodegree k n - (k : ℝ) ^ 2 / n) ^ 2 +
          ((k : ℝ) - (k : ℝ) ^ 2 / n) ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
      simp
      ring
    _ = _ := by
      rw [meanCodegree, Nat.cast_sub hn.le]
      norm_num
      field_simp [hnR, hn1R]
      ring

end LatinRectangles
