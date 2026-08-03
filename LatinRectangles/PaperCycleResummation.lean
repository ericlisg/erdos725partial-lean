import LatinRectangles.CycleResummation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Cycle resummation under the literal operator-norm hypothesis

This file replaces the convenient line-norm sufficient condition in
`CycleResummation` by the exact Euclidean operator-norm condition displayed
in the paper.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LatinRectangles

/-- Every eigenvalue of `EᵀE` is bounded by the square of the Euclidean
operator norm of `E`. -/
theorem permanentGramEigenvalue_le_sq_l2OperatorNorm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    permanentGramEigenvalue E i ≤ ‖E‖ ^ 2 := by
  let hG := permanentGram_isHermitian E
  let x : Fin n → ℝ := (hG.eigenvectorBasis i).ofLp
  let eig : ℝ := hG.eigenvalues i
  have hxne : x ≠ 0 := by
    exact (WithLp.ofLp_eq_zero 2).ne.mpr
      (hG.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hxj⟩ := Function.ne_iff.mp hxne
  have hxsum : 0 < ∑ q, x q ^ 2 := by
    apply Finset.sum_pos'
    · intro q _
      positivity
    · exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hxj⟩
  have heig := hG.mulVec_eigenvectorBasis i
  have hleft : ∑ q, x q * (permanentGram E).mulVec x q =
      eig * ∑ q, x q ^ 2 := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hquad : eig * ∑ q, x q ^ 2 = ∑ a, E.mulVec x a ^ 2 := by
    rw [← hleft, permanentGram]
    exact transpose_mul_self_quadratic E x
  have hopNorm := Matrix.l2_opNorm_mulVec E (WithLp.toLp 2 x)
  have hopNormSq := pow_le_pow_left₀ (norm_nonneg _)
    hopNorm 2
  have hop : ∑ a, E.mulVec x a ^ 2 ≤
      ‖E‖ ^ 2 * ∑ q, x q ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow]
      using hopNormSq
  have hprod : eig * ∑ q, x q ^ 2 ≤
      ‖E‖ ^ 2 * ∑ q, x q ^ 2 := hquad.le.trans hop
  have heigle : eig ≤ ‖E‖ ^ 2 := by nlinarith
  simpa only [permanentGramEigenvalue, hG, eig] using heigle

/-- Literal form of the paper's zero-excess cycle resummation:

`sum_(ell >= 1) z^(2 ell)/(2 ell) tr((EᵀE)^ell)
  = -1/2 log det(I-z²EᵀE)`

under exactly the displayed Euclidean operator-norm hypothesis
`|z| * ‖E‖op < 1`. -/
theorem hasSum_paperCycleSeriesTerm_logDet_of_l2OperatorNorm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ)
    (hsmall : |z| * ‖E‖ < 1) :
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
    have hscale : 1 / t ^ 2 = z ^ 2 := by
      dsimp [t]
      field_simp [habsne]
      nlinarith [sq_abs z]
    have hscaled : scaledPermanentGram E t =
        (z ^ 2) • permanentGram E := by
      rw [scaledPermanentGram, hscale]
    have hproduct0 : 0 ≤ |z| * ‖E‖ :=
      mul_nonneg (abs_nonneg z) (norm_nonneg E)
    have hproductSq : (|z| * ‖E‖) ^ 2 < 1 := by
      nlinarith [sq_nonneg (|z| * ‖E‖)]
    have heigen : ∀ i : Fin n,
        |permanentGramEigenvalue E i / t ^ 2| < 1 := by
      intro i
      have hlam0 := permanentGramEigenvalue_nonneg E i
      have hlamle := permanentGramEigenvalue_le_sq_l2OperatorNorm E i
      have hterm0 : 0 ≤ permanentGramEigenvalue E i / t ^ 2 := by
        positivity
      rw [abs_of_nonneg hterm0]
      calc
        permanentGramEigenvalue E i / t ^ 2 =
            z ^ 2 * permanentGramEigenvalue E i := by
          rw [div_eq_mul_inv, show (t ^ 2)⁻¹ = 1 / t ^ 2 by ring, hscale]
          ring
        _ ≤ z ^ 2 * ‖E‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlamle (sq_nonneg z)
        _ = (|z| * ‖E‖) ^ 2 := by
          rw [mul_pow, sq_abs]
        _ < 1 := hproductSq
    have hbase := hasSum_permanentCycleSeriesTerm E t heigen
    have hpos : ∀ i : Fin n,
        0 < 1 - permanentGramEigenvalue E i / t ^ 2 := by
      intro i
      apply sub_pos.mpr
      have hterm0 : 0 ≤ permanentGramEigenvalue E i / t ^ 2 := by
        exact div_nonneg (permanentGramEigenvalue_nonneg E i) (sq_nonneg t)
      simpa [abs_of_nonneg hterm0] using heigen i
    have hlog : Real.log (Matrix.det (1 - scaledPermanentGram E t)) =
        ∑ i, Real.log (1 - permanentGramEigenvalue E i / t ^ 2) := by
      rw [det_one_sub_scaledPermanentGram_eq_prod_gramEigenvalues]
      exact Real.log_prod fun i _ ↦ (hpos i).ne'
    have hpotential : permanentEigenPotential E t =
        permanentDeterminantPotential E t := by
      rw [permanentEigenPotential, permanentDeterminantPotential, hlog,
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hpotential] at hbase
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
