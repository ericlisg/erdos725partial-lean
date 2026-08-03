import LatinRectangles.SmallHeightChecks

/-!
# The reproducible height-three check

This module formalizes the exact identity in the paper's appendix and then
evaluates it through an inclusion--exclusion permanent formula.
-/

open scoped BigOperators

namespace LatinRectangles

/-- After the first row is relabelled to the identity, this is the zero--one
matrix whose perfect matchings are the possible third rows.  Its first index
is the paper's column `c`, and its second index is the symbol `s`. -/
def heightThreeForbiddenMatrix {n : ℕ} (pi : derangements (Fin n)) :
    Matrix (Fin n) (Fin n) ℕ :=
  fun c s ↦ if s ≠ c ∧ s ≠ pi.1 c then 1 else 0

/-- The derangement represented by an extension of a one-row rectangle,
after conjugating its symbols by the inverse first row. -/
noncomputable def relativeDerangement {n : ℕ} (R : LatinRectangle 1 n)
    (p : Extensions R) : derangements (Fin n) :=
  oneRowExtensionsEquivDerangements R p

theorem extension_value_eq_firstRow_relativeDerangement {n : ℕ}
    (R : LatinRectangle 1 n) (p : Extensions R) (c : Fin n) :
    p.1 c = R.row 0 ((relativeDerangement R p).1 c) := by
  change p.1 c = R.row 0
    (((oneRowExtensionsEquivDerangements R p).1) c)
  simp [oneRowExtensionsEquivDerangements]

/-- Up to the symbol relabelling supplied by the first row, the residual
matrix after two rows is the transpose of the paper's `A_pi`. -/
theorem residualMatrix_append_one_eq_heightThreeForbiddenMatrix {n : ℕ}
    (R : LatinRectangle 1 n) (p : Extensions R) :
    residualMatrix (append R p) =
      (Matrix.transpose
        (heightThreeForbiddenMatrix (relativeDerangement R p))).submatrix
        (R.row 0).symm id := by
  classical
  ext s c
  have hused : Used (append R p) c s ↔ R.row 0 c = s ∨ p.1 c = s := by
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro hi
        right
        simpa [append] using hi
      · intro hi
        have hj : j = 0 := Subsingleton.elim j 0
        subst j
        left
        simpa [append] using hi
    · rintro (h | h)
      · exact ⟨0, by simpa [append]⟩
      · exact ⟨1, by simpa [append]⟩
  simp only [residualMatrix, Matrix.submatrix_apply, Matrix.transpose_apply,
    Function.id_def, indicator, heightThreeForbiddenMatrix]
  have hp := extension_value_eq_firstRow_relativeDerangement R p c
  simp only [hused, not_or]
  change (if R.row 0 c ≠ s ∧ p.1 c ≠ s then 1 else 0) =
    if (R.row 0).symm s ≠ c ∧
      (R.row 0).symm s ≠ (relativeDerangement R p).1 c then 1 else 0
  rw [hp]
  have hne (x : Fin n) :
      R.row 0 x ≠ s ↔ (R.row 0).symm s ≠ x := by
    constructor
    · intro h hx
      apply h
      calc
        R.row 0 x = R.row 0 ((R.row 0).symm s) := congrArg (R.row 0) hx.symm
        _ = s := (R.row 0).apply_symm_apply s
    · intro h hx
      apply h
      calc
        (R.row 0).symm s = (R.row 0).symm (R.row 0 x) :=
          congrArg (R.row 0).symm hx.symm
        _ = x := (R.row 0).symm_apply_apply x
  simp only [hne c, hne ((relativeDerangement R p).1 c)]

/-- Hence every fixed first row and relative derangement has exactly
`per(A_pi)` third rows. -/
theorem extensionCount_append_one_eq_permanent_heightThreeForbiddenMatrix
    {n : ℕ} (R : LatinRectangle 1 n) (p : Extensions R) :
    extensionCount (append R p) =
      Matrix.permanent (heightThreeForbiddenMatrix (relativeDerangement R p)) := by
  rw [extensionCount_eq_permanent,
    residualMatrix_append_one_eq_heightThreeForbiddenMatrix]
  calc
    Matrix.permanent
        ((Matrix.transpose
          (heightThreeForbiddenMatrix (relativeDerangement R p))).submatrix
          (R.row 0).symm id) =
      Matrix.permanent
        (Matrix.transpose
          (heightThreeForbiddenMatrix (relativeDerangement R p))) :=
        Matrix.permanent_permute_cols _ _
    _ = Matrix.permanent
        (heightThreeForbiddenMatrix (relativeDerangement R p)) :=
      Matrix.permanent_transpose _

/-- The reduced height-three count, before restoring the arbitrary first
row. -/
def heightThreeReducedCount (n : ℕ) : ℕ :=
  ∑ pi : derangements (Fin n),
    Matrix.permanent (heightThreeForbiddenMatrix pi)

theorem sum_extensionCount_two_eq_sigma (n : ℕ) :
    (∑ R : LatinRectangle 2 n, extensionCount R) =
      ∑ Rp : Σ R : LatinRectangle 1 n, Extensions R,
        extensionCount (append Rp.1 Rp.2) := by
  symm
  apply Fintype.sum_equiv (appendEquiv 1 n)
  intro Rp
  rfl

theorem sum_extensions_one_eq_heightThreeReducedCount {n : ℕ}
    (R : LatinRectangle 1 n) :
    (∑ p : Extensions R, extensionCount (append R p)) =
      heightThreeReducedCount n := by
  calc
    (∑ p : Extensions R, extensionCount (append R p)) =
        ∑ p : Extensions R,
          Matrix.permanent
            (heightThreeForbiddenMatrix (relativeDerangement R p)) := by
      apply Finset.sum_congr rfl
      intro p _hp
      exact extensionCount_append_one_eq_permanent_heightThreeForbiddenMatrix R p
    _ = ∑ pi : derangements (Fin n),
          Matrix.permanent (heightThreeForbiddenMatrix pi) := by
      apply Fintype.sum_equiv (oneRowExtensionsEquivDerangements R)
      intro p
      rfl
    _ = heightThreeReducedCount n := rfl

theorem sum_extensionCount_two_eq_rectangleCount_one_mul_reduced (n : ℕ) :
    (∑ R : LatinRectangle 2 n, extensionCount R) =
      rectangleCount 1 n * heightThreeReducedCount n := by
  rw [sum_extensionCount_two_eq_sigma, Fintype.sum_sigma]
  simp_rw [sum_extensions_one_eq_heightThreeReducedCount]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Literal exact identity from the paper:

`L_{3,n} = n! * sum_{pi in D_n} per(A_pi)`.
-/
theorem rectangleCount_three_eq_factorial_mul_sum_permanent (n : ℕ) :
    rectangleCount 3 n = n.factorial *
      ∑ pi : derangements (Fin n),
        Matrix.permanent (heightThreeForbiddenMatrix pi) := by
  rw [show 3 = 2 + 1 by omega, rectangleCount_succ,
    sum_extensionCount_two_eq_rectangleCount_one_mul_reduced,
    rectangleCount_one]
  rfl

end LatinRectangles
