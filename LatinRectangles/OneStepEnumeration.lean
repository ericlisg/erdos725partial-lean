import LatinRectangles.OneStepRigidity
import LatinRectangles.Enumeration

/-!
# From the fixed-scale residual estimate to quantitative enumeration

This module joins the proved one-row error calculation to the exact
telescoping theorem.  Its sole remaining analytic input is the uniform
fixed-scale matching approximation for each residual matrix.
-/

namespace LatinRectangles

/-- The explicit absolute coefficient produced by the one-row calculation
from a fixed-scale logarithmic/matching coefficient `Cfix`. -/
noncomputable def oneStepMainConstant (Cfix : ℝ) : ℝ :=
  2 * Cfix + 16000 + 2 * (1024 : ℝ) ^ 3 + 1

theorem oneStepMainConstant_nonneg {Cfix : ℝ} (hCfix : 0 ≤ Cfix) :
    0 ≤ oneStepMainConstant Cfix := by
  unfold oneStepMainConstant
  positivity

/-- Completely finite telescoping consequence of uniform fixed-scale
matching estimates for all rows below `k`. -/
theorem quantitative_enumeration_of_uniform_fixedT {n k : ℕ}
    (hn : 1024 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsmall : oneStepMainConstant Cfix * (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2)
    (hfix : ∀ m ∈ Finset.range k,
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
      oneStepMainConstant Cfix * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hkn : k < n := by omega
  apply quantitative_enumeration_of_one_step hkn
    (oneStepMainConstant_nonneg hCfix) hsmall
  intro m hm
  have hmk : m < k := Finset.mem_range.mp hm
  have hmline : 64 * m ≤ n := by omega
  have hstep := one_step_relative_error_le_of_fixedT_polynomial_all
    hn hmline hCfix (hfix m hm)
  simpa [extensionRatio, oneStepMainConstant] using hstep

theorem quantitative_enumeration_coarse_of_uniform_fixedT {n k : ℕ}
    (hn : 1024 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsmall : oneStepMainConstant Cfix * (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2)
    (hfix : ∀ m ∈ Finset.range k,
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
      oneStepMainConstant Cfix * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        (k : ℝ) / (2 * (n - k : ℕ)) := by
  have hkn : k < n := by omega
  apply quantitative_enumeration_coarse_of_one_step hkn
    (oneStepMainConstant_nonneg hCfix) hsmall
  intro m hm
  have hmk : m < k := Finset.mem_range.mp hm
  have hmline : 64 * m ≤ n := by omega
  have hstep := one_step_relative_error_le_of_fixedT_polynomial_all
    hn hmline hCfix (hfix m hm)
  simpa [extensionRatio, oneStepMainConstant] using hstep

end LatinRectangles
