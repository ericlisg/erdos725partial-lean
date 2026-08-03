import LatinRectangles.PermanentLogApproximation

/-!
# The paper's exact matrix line norm

The analytic development is conveniently stated for any common upper bound
`s` on the row and column `ℓ¹` norms.  This file defines the literal quantity
`s(E)` from the paper and specializes the unconditional small-line permanent
theorem to that exact value.
-/

open Filter
open scoped BigOperators Matrix Topology

namespace LatinRectangles

/-- The `ℓ¹` norm of a row, recorded in `ℝ≥0` so that finite suprema also
cover the empty matrix without a separate convention. -/
noncomputable def matrixRowLineNormNNReal {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : NNReal :=
  ∑ j, ⟨|E i j|, abs_nonneg _⟩

/-- The `ℓ¹` norm of a column. -/
noncomputable def matrixColumnLineNormNNReal {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : NNReal :=
  ∑ i, ⟨|E i j|, abs_nonneg _⟩

/-- The exact common row/column line norm `s(E)` used in the paper. -/
noncomputable def matrixLineNormNNReal {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) : NNReal :=
  max (Finset.univ.sup (matrixRowLineNormNNReal E))
    (Finset.univ.sup (matrixColumnLineNormNNReal E))

/-- Real-valued form of the paper's line norm. -/
noncomputable def matrixLineNorm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  matrixLineNormNNReal E

theorem matrixLineNorm_nonneg {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixLineNorm E := by
  exact NNReal.zero_le_coe

theorem matrix_row_l1_le_lineNorm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (∑ j, |E i j|) ≤ matrixLineNorm E := by
  have hrow : matrixRowLineNormNNReal E i ≤
      matrixLineNormNNReal E :=
    (Finset.le_sup (s := Finset.univ)
      (f := matrixRowLineNormNNReal E) (Finset.mem_univ i)).trans
        (le_max_left _ _)
  have hcoe := NNReal.coe_le_coe.mpr hrow
  simpa [matrixRowLineNormNNReal, matrixLineNorm] using hcoe

theorem matrix_column_l1_le_lineNorm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (∑ i, |E i j|) ≤ matrixLineNorm E := by
  have hcol : matrixColumnLineNormNNReal E j ≤
      matrixLineNormNNReal E :=
    (Finset.le_sup (s := Finset.univ)
      (f := matrixColumnLineNormNNReal E) (Finset.mem_univ j)).trans
        (le_max_right _ _)
  have hcoe := NNReal.coe_le_coe.mpr hcol
  simpa [matrixColumnLineNormNNReal, matrixLineNorm] using hcoe

/-- The literal line norm supplies the least bookkeeping needed by the
small-line analytic theorem. -/
theorem smallLineNormConditions_matrixLineNorm {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {C₀ : ℝ}
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0)
    (hshift : ∀ i j, 0 ≤ 1 + E i j)
    (hentry : ∀ i j, |E i j| ≤ C₀) :
    SmallLineNormConditions E (matrixLineNorm E) C₀ where
  row_sum_zero := hrow
  column_sum_zero := hcol
  shifted_nonneg := hshift
  entry_abs_le := hentry
  row_l1_le := matrix_row_l1_le_lineNorm E
  column_l1_le := matrix_column_l1_le_lineNorm E

/-- The unconditional small-line permanent theorem stated with exactly the
paper's quantity `s(E)`, rather than an auxiliary upper bound. -/
theorem exists_threshold_matrixLineNorm_log_permanent
    (η : ℕ → ℝ) {C₀ : ℝ}
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0)) (hC₀ : 0 ≤ C₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ E : Matrix (Fin n) (Fin n) ℝ,
        (∀ i, ∑ j, E i j = 0) →
        (∀ j, ∑ i, E i j = 0) →
        (∀ i j, 0 ≤ 1 + E i j) →
        (∀ i j, |E i j| ≤ C₀) →
        matrixLineNorm E ≤ η n * (n : ℝ) →
          let p := Matrix.permanent (allOnesMatrix n + E) /
            (n.factorial : ℝ)
          0 < p ∧
            |Real.log p + (1 / 2 : ℝ) *
                Real.log (Matrix.det (1 - scaledPermanentGram E n))| ≤
              smallLinePermanentLogConstant C₀ *
                matrixLineNorm E / (n : ℝ) ^ 2 := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_threshold_small_line_log_permanent η hη0 hη hC₀
  refine ⟨n₀, ?_⟩
  intro n hn E hrow hcol hshift hentry hs
  exact hn₀ n hn E (matrixLineNorm E)
    (smallLineNormConditions_matrixLineNorm hrow hcol hshift hentry)
    (matrixLineNorm_nonneg E) hs

end LatinRectangles
