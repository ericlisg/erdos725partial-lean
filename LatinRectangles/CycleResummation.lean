import LatinRectangles.CycleSector

/-!
# The literal zero-excess cycle resummation

This file packages the spectral cycle series in the variables used in the
paper.  It is a small bridge from the inverse-scale formulation in
`CycleSeries`: putting `t = |z|⁻¹` turns the scaled Gram matrix into
`z² EᵀE` and leaves every even cycle weight unchanged.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The length-`2 * ell` term of the paper's zero-excess cycle series. -/
noncomputable def paperCycleSeriesTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) (ell : ℕ) : ℝ :=
  z ^ (2 * ell) / (2 * ell : ℝ) *
    Matrix.trace ((permanentGram E) ^ ell)

/-- Literal zero-excess cycle resummation from the paper:

`sum_(ell >= 1) z^(2 ell)/(2 ell) tr((EᵀE)^ell)
  = -1/2 log det(I - z² EᵀE)`.

The paper's explicit smallness hypothesis `|z| * s < 1`, together with the
small-line bound by `s`, supplies the spectral radius condition. -/
theorem hasSum_paperCycleSeriesTerm_logDet {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hzs : |z| * s < 1) :
    HasSum (fun m : ℕ ↦ paperCycleSeriesTerm E z (m + 1))
      (-(1 / 2 : ℝ) * Real.log
        (Matrix.det (1 - (z ^ 2) • permanentGram E))) := by
  by_cases hz : z = 0
  · subst z
    simpa [paperCycleSeriesTerm] using
      (hasSum_zero : HasSum (fun _m : ℕ ↦ (0 : ℝ)) 0)
  · let t : ℝ := |z|⁻¹
    have habsz : 0 < |z| := abs_pos.mpr hz
    have ht : 0 < t := inv_pos.mpr habsz
    have habsne : |z| ≠ 0 := habsz.ne'
    have hzs0 : 0 ≤ |z| * s := mul_nonneg (abs_nonneg z) hs
    have hsmall : s ^ 2 / t ^ 2 < 1 := by
      have heq : s ^ 2 / t ^ 2 = (|z| * s) ^ 2 := by
        dsimp [t]
        field_simp [habsne]
      rw [heq]
      nlinarith
    have hscale : 1 / t ^ 2 = z ^ 2 := by
      dsimp [t]
      field_simp [habsne]
      nlinarith [sq_abs z]
    have hscaled : scaledPermanentGram E t =
        (z ^ 2) • permanentGram E := by
      rw [scaledPermanentGram, hscale]
    have hbase :=
      hasSum_permanentCycleSeriesTerm_determinant h hs ht hsmall
    have hterm : ∀ m : ℕ,
        permanentCycleSeriesTerm E t m =
          paperCycleSeriesTerm E z (m + 1) := by
      intro m
      rw [permanentCycleSeriesTerm_eq_trace, paperCycleSeriesTerm, hscaled,
        smul_pow, Matrix.trace_smul]
      simp only [smul_eq_mul]
      rw [show (z ^ 2) ^ (m + 1) = z ^ (2 * (m + 1)) by
        exact (pow_mul z 2 (m + 1)).symm]
      have hm : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm]
      norm_num
    have hseries :
        HasSum (fun m : ℕ ↦ paperCycleSeriesTerm E z (m + 1))
          (permanentDeterminantPotential E t) := by
      exact HasSum.congr_fun hbase (fun m ↦ (hterm m).symm)
    rw [permanentDeterminantPotential, hscaled] at hseries
    exact hseries

end LatinRectangles
