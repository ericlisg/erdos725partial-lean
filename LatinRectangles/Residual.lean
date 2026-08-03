import LatinRectangles.Permanent

/-!
# Residual matrices and their exact line bounds

This is the deterministic matrix calculation in Section 3 of the paper.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The real residual adjacency matrix in the paper's column--symbol
orientation. -/
noncomputable def residualMatrixReal {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun c s ↦ (indicator (¬ Used R c s) : ℝ)

/-- The deviation `E = -(n/(n-k)) C` which puts the normalized residual
matrix in the form `J + E`. -/
noncomputable def residualDeviation {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (-(n : ℝ) / (n - k : ℕ)) • centeredMatrix R

theorem residualDeviation_apply_of_used {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (c s : Fin n) (h : Used R c s) :
    residualDeviation R c s = -1 := by
  have hle : k ≤ n := hkn.le
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hkn))
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  change (-(n : ℝ) / (n - k : ℕ)) * centeredMatrix R c s = -1
  rw [centeredMatrix_apply]
  simp [usedMatrix, indicator, h]
  rw [Nat.cast_sub hle]
  have hd' : (n : ℝ) - k ≠ 0 := by
    rw [← Nat.cast_sub hle]
    exact hd
  field_simp [hd']

theorem residualDeviation_apply_of_not_used {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (c s : Fin n) (h : ¬ Used R c s) :
    residualDeviation R c s = (k : ℝ) / (n - k : ℕ) := by
  have hle : k ≤ n := hkn.le
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hkn))
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  change (-(n : ℝ) / (n - k : ℕ)) * centeredMatrix R c s = (k : ℝ) / (n - k : ℕ)
  rw [centeredMatrix_apply]
  simp [usedMatrix, indicator, h]
  rw [Nat.cast_sub hle]
  have hd' : (n : ℝ) - k ≠ 0 := by
    rw [← Nat.cast_sub hle]
    exact hd
  field_simp [hd']

theorem residualDeviation_abs_apply {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (c s : Fin n) :
    |residualDeviation R c s| =
      usedMatrix R c s + ((k : ℝ) / (n - k : ℕ)) * (1 - usedMatrix R c s) := by
  classical
  by_cases h : Used R c s
  · rw [residualDeviation_apply_of_used hkn R c s h]
    simp [usedMatrix, indicator, h]
  · rw [residualDeviation_apply_of_not_used hkn R c s h]
    have hd : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
    have hk : (0 : ℝ) ≤ k := by positivity
    rw [abs_of_nonneg (div_nonneg hk hd.le)]
    simp [usedMatrix, indicator, h]

theorem residualDeviation_row_l1 {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, |residualDeviation R c s| = 2 * k := by
  have hle : k ≤ n := hkn.le
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  simp_rw [residualDeviation_abs_apply hkn]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [usedMatrix_row_sum]
  simp
  rw [usedMatrix_row_sum]
  rw [Nat.cast_sub hle]
  have hd' : (n : ℝ) - k ≠ 0 := by
    rw [← Nat.cast_sub hle]
    exact hd
  field_simp [hd']; ring

theorem residualDeviation_column_l1 {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, |residualDeviation R c s| = 2 * k := by
  have hle : k ≤ n := hkn.le
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  simp_rw [residualDeviation_abs_apply hkn]
  rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  rw [usedMatrix_column_sum]
  simp
  rw [usedMatrix_column_sum]
  rw [Nat.cast_sub hle]
  have hd' : (n : ℝ) - k ≠ 0 := by
    rw [← Nat.cast_sub hle]
    exact hd
  field_simp [hd']; ring

theorem residualDeviation_row_sum {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, residualDeviation R c s = 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  simp [residualDeviation, ← Finset.mul_sum, centeredMatrix_row_sum hn]

theorem residualDeviation_column_sum {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, residualDeviation R c s = 0 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  simp [residualDeviation, ← Finset.mul_sum, centeredMatrix_column_sum hn]

theorem residualDeviation_abs_le_one {k n : ℕ} (hhalf : 2 * k ≤ n)
    (R : LatinRectangle k n) (c s : Fin n) :
    |residualDeviation R c s| ≤ 1 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
  have hkn : k < n := by omega
  by_cases h : Used R c s
  · rw [residualDeviation_apply_of_used hkn R c s h]
    norm_num
  · rw [residualDeviation_apply_of_not_used hkn R c s h]
    rw [abs_of_nonneg (by positivity)]
    have hkd : k ≤ n - k := by omega
    exact (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hkn)).2 (by exact_mod_cast hkd)

theorem residual_normalization {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    ((n : ℝ) / (n - k : ℕ)) • residualMatrixReal R =
      allOnesMatrix n + residualDeviation R := by
  ext c s
  classical
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, allOnesMatrix]
  by_cases h : Used R c s
  · rw [residualDeviation_apply_of_used hkn R c s h]
    simp [residualMatrixReal, indicator, h]
  · rw [residualDeviation_apply_of_not_used hkn R c s h]
    have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
    have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
    simp [residualMatrixReal, indicator, h]
    rw [Nat.cast_sub hkn.le]
    have hd' : (n : ℝ) - k ≠ 0 := by
      rw [← Nat.cast_sub hkn.le]
      exact hd
    field_simp [hd']; ring

/-- The natural extension permanent, coerced to `ℝ`, is the permanent of
the real residual matrix (in the transposed column--symbol orientation). -/
theorem extensionCount_cast_eq_permanent_residualReal {k n : ℕ}
    (R : LatinRectangle k n) :
    (extensionCount R : ℝ) = Matrix.permanent (residualMatrixReal R) := by
  classical
  rw [extensionCount_eq_permanent]
  rw [← Matrix.permanent_transpose (residualMatrixReal R)]
  simp only [Matrix.permanent, Matrix.transpose_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro i _
  rfl

/-- Exact scaling identity behind the pointwise residual-permanent formula. -/
theorem extensionCount_scaled_permanent {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    (extensionCount R : ℝ) =
      (((n - k : ℕ) : ℝ) / n) ^ n *
        Matrix.permanent (allOnesMatrix n + residualDeviation R) := by
  have hnNat : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hnNat.ne'
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  have hnorm := residual_normalization hkn R
  have hper := congrArg Matrix.permanent hnorm
  rw [Matrix.permanent_smul, Fintype.card_fin] at hper
  have hratio :
      ((((n - k : ℕ) : ℝ) / n) ^ n) *
          (((n : ℝ) / (n - k : ℕ)) ^ n) = 1 := by
    rw [← mul_pow]
    have hbase :
        (((n - k : ℕ) : ℝ) / n) *
            ((n : ℝ) / (n - k : ℕ)) = 1 := by
      field_simp [hn, hd]
    rw [hbase, one_pow]
  rw [extensionCount_cast_eq_permanent_residualReal]
  calc
    Matrix.permanent (residualMatrixReal R) =
        (((n - k : ℕ) : ℝ) / n) ^ n *
          (((n : ℝ) / (n - k : ℕ)) ^ n *
            Matrix.permanent (residualMatrixReal R)) := by
      rw [← mul_assoc, hratio, one_mul]
    _ = (((n - k : ℕ) : ℝ) / n) ^ n *
        Matrix.permanent (allOnesMatrix n + residualDeviation R) := by
      rw [hper]

/-- The residual deviation satisfies the universal permanent theorem's
hypotheses with the exact line bound `2k` and entry bound one. -/
theorem residualDeviation_smallLineNormConditions {k n : ℕ}
    (hn : 0 < n) (hhalf : 2 * k ≤ n) (R : LatinRectangle k n) :
    SmallLineNormConditions (residualDeviation R) (2 * k) 1 := by
  have hkn : k < n := by omega
  refine
    { row_sum_zero := residualDeviation_row_sum hkn R
      column_sum_zero := residualDeviation_column_sum hkn R
      shifted_nonneg := ?_
      entry_abs_le := residualDeviation_abs_le_one hhalf R
      row_l1_le := fun i ↦ (residualDeviation_row_l1 hkn R i).le
      column_l1_le := fun j ↦ (residualDeviation_column_l1 hkn R j).le }
  intro i j
  have habs := residualDeviation_abs_le_one hhalf R i j
  linarith [(abs_le.mp habs).1]

end LatinRectangles
