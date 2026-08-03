import LatinRectangles.PermanentLogApproximation
import LatinRectangles.ResidualPermanentLog
import LatinRectangles.ConnectedPrefixIdentity
import LatinRectangles.ResidualTruncation
import LatinRectangles.SublinearFixedT

/-!
# Unconditional pointwise residual permanent theorem

The generic small-line logarithmic permanent theorem is specialized here to
the normalized residual graph of every Latin rectangle in a sublinear height
range.  The connected-prefix identity supplies its fixed-scale input without
any remaining assumption.
-/

open Filter
open scoped Topology

namespace LatinRectangles

noncomputable def residualFixedTLogConstant : ℝ :=
  positiveExcessTruncationConstant 1 + 96 + 4

noncomputable def residualPermanentLogConstant : ℝ :=
  2 * permanentLogApproximationConstant 1 residualFixedTLogConstant

theorem residualFixedTLogConstant_nonneg :
    0 ≤ residualFixedTLogConstant := by
  unfold residualFixedTLogConstant
  linarith [positiveExcessTruncationConstant_nonneg 1]

theorem residualPermanentLogConstant_nonneg :
    0 ≤ residualPermanentLogConstant := by
  unfold residualPermanentLogConstant
  exact mul_nonneg (by norm_num)
    (permanentLogApproximationConstant_nonneg (by norm_num)
      residualFixedTLogConstant_nonneg)

/-- Uniform normalized residual-permanent log bound with an explicit
`O(m/n²)` constant. -/
theorem eventualNormalizedResidualPermanentLogBound
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    EventualNormalizedResidualPermanentLogBound K
      residualPermanentLogConstant := by
  let Clog : ℝ := residualFixedTLogConstant
  let A : ℝ := permanentAdditiveApproximationConstant 1 Clog
  have hClog : 0 ≤ Clog := by
    simpa only [Clog] using residualFixedTLogConstant_nonneg
  have hA : 0 ≤ A := by
    exact permanentAdditiveApproximationConstant_nonneg (by norm_num) hClog
  have hvalid := eventually_valid_residual_truncation K hK
  have hline := eventually_sixtyFour_mul_le_of_sublinear K hK
  have hfixedSmall := eventually_sublinear_smallness K
    (C := 2 * Clog) (mul_nonneg (by norm_num) hClog) hK
  have hadditiveSmall := eventually_sublinear_smallness K
    (C := 2 * A) (mul_nonneg (by norm_num) hA) hK
  filter_upwards [eventually_ge_atTop (1024 : ℕ), hvalid, hline,
      hfixedSmall, hadditiveSmall]
      with n hn hvalidn hlinen hfixedn hadditiven
  intro m hm R
  have hmline : 64 * m ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hhalf : 2 * m ≤ n := by omega
  obtain ⟨hp, hthreshold⟩ := hvalidn m hm
  have hE : SmallLineNormConditions (residualDeviation R) (2 * (m : ℝ)) 1 :=
    residualDeviation_smallLineNormConditions hnpos hhalf R
  have hthreshold' :
      72 * max 1 (1 : ℝ) * (standardTruncationOrder n : ℝ) ^ 3 ≤
        (n : ℝ) := by
    simpa using hthreshold
  have hlog : FixedTLogApproximation
      (residualDeviation R) (2 * (m : ℝ)) Clog := by
    simpa only [Clog, residualFixedTLogConstant, mul_one] using
      (fixedTLogApproximation_of_errorDecomposition hp hE (by norm_num)
        hthreshold' (fixedTErrorDecomposition hp hE))
  have hsmall : 32 * (2 * (m : ℝ)) ≤ (n : ℝ) := by
    have hh : (64 : ℝ) * m ≤ n := by exact_mod_cast hmline
    nlinarith
  have hexpsmall : 4 * (1 : ℝ) * (2 * (m : ℝ)) ≤ (n : ℝ) := by
    have hh : (8 : ℝ) * m ≤ n := by
      exact_mod_cast (show 8 * m ≤ n by omega)
    nlinarith
  have hmreal : (m : ℝ) ≤ K n := by exact_mod_cast hm
  have hfixed : Clog * (2 * (m : ℝ)) / (n : ℝ) ^ 2 ≤ 1 := by
    calc
      Clog * (2 * (m : ℝ)) / (n : ℝ) ^ 2 =
          (2 * Clog) * (m : ℝ) / (n : ℝ) ^ 2 := by ring
      _ ≤ (2 * Clog) * (K n : ℝ) / (n : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 := hfixedn
      _ ≤ 1 := by norm_num
  have hadditive : A * (2 * (m : ℝ)) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    calc
      A * (2 * (m : ℝ)) / (n : ℝ) ^ 2 =
          (2 * A) * (m : ℝ) / (n : ℝ) ^ 2 := by ring
      _ ≤ (2 * A) * (K n : ℝ) / (n : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 := hadditiven
  have hpaper := small_line_log_permanent_of_fixedTLog
    hn hE (by positivity) (by norm_num) hClog hsmall hexpsmall
      hfixed (by simpa only [A] using hadditive) hlog
  have hkn : m < n := by omega
  have hgram := scaledPermanentGram_residualDeviation_eq_normalizedGram hkn R
  have hbound := hpaper.2
  rw [hgram] at hbound
  unfold residualPermanentLogError determinantPotential
  change |Real.log
      (Matrix.permanent (allOnesMatrix n + residualDeviation R) /
        (n.factorial : ℝ)) -
      (-(1 / 2 : ℝ) * Real.log (Matrix.det (1 - normalizedGram R)))| ≤ _
  calc
    _ ≤ permanentLogApproximationConstant 1 Clog *
          (2 * (m : ℝ)) / (n : ℝ) ^ 2 := by
      convert hbound using 1
      all_goals ring
    _ = residualPermanentLogConstant * (m : ℝ) / (n : ℝ) ^ 2 := by
      unfold residualPermanentLogConstant
      simp only [Clog, residualFixedTLogConstant]
      ring

/-- The exact pointwise residual-permanent formula from the paper, uniformly
for every `m ≤ K(n)`, with an explicit absolute error constant. -/
theorem pointwise_residual_permanent
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    EventualPointwiseResidualPermanentLogFormula K
      residualPermanentLogConstant :=
  eventualPointwiseResidualPermanentLogFormula_of_bound hK
    (eventualNormalizedResidualPermanentLogBound K hK)

end LatinRectangles
