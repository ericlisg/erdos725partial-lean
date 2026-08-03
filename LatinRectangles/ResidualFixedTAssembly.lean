import LatinRectangles.FixedTErrorAssembly
import LatinRectangles.ResidualTruncation
import LatinRectangles.SublinearFixedT

/-!
# Uniform fixed-scale assembly for residual Latin rectangles

This module lifts the fixed-matrix logarithmic assembly uniformly over every
residual matrix below a prescribed sublinear height.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- An eventual exact error decomposition for every residual matrix yields
the uniform exponentiated fixed-scale estimate consumed by the one-row
enumeration theorem. -/
theorem eventually_uniformResidualFixedTMatchingApproximation_of_decomposition
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      ∀ R : LatinRectangle m n,
        FixedTErrorDecomposition (residualDeviation R)
          (standardTruncationOrder n)) :
    ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n
        (6 * (positiveExcessTruncationConstant 1 + 96 + 4)) := by
  let Clog : ℝ := positiveExcessTruncationConstant 1 + 96 + 4
  have hClog0 : 0 ≤ Clog := by
    dsimp only [Clog]
    linarith [positiveExcessTruncationConstant_nonneg 1]
  have hvalid := eventually_valid_residual_truncation K hK
  have hline := eventually_sixtyFour_mul_le_of_sublinear K hK
  have herr := eventually_sublinear_smallness K
    (C := 2 * Clog) (mul_nonneg (by norm_num) hClog0) hK
  filter_upwards [hvalid, hline, herr, hdecomp,
    eventually_ge_atTop (1 : ℕ)] with n hvalidn hlinen herrn hdecompn hn
  intro m hm
  have hmKlt : m < K n := Finset.mem_range.mp hm
  have hmK : m ≤ K n := hmKlt.le
  have hmline : 64 * m ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnone : 1 ≤ n := by omega
  have hhalf : 2 * m ≤ n := by omega
  obtain ⟨hp, hthreshold⟩ := hvalidn m hmK
  intro R
  have hER : SmallLineNormConditions (residualDeviation R) (2 * m) 1 :=
    residualDeviation_smallLineNormConditions hnpos hhalf R
  have hthreshold' :
      72 * max 1 (1 : ℝ) * (standardTruncationOrder n : ℝ) ^ 3 ≤
        (n : ℝ) := by
    simpa using hthreshold
  have hlog : FixedTLogApproximation (residualDeviation R) (2 * m) Clog := by
    simpa only [Clog, mul_one] using
      (fixedTLogApproximation_of_errorDecomposition hp hER (by norm_num)
        hthreshold' (hdecompn m hm R))
  have hsmall : 4 * (2 * (m : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast (show 4 * (2 * m) ≤ n by omega)
  have hexpsmall : 4 * (1 : ℝ) * (2 * (m : ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast (show 4 * 1 * (2 * m) ≤ n by omega)
  have herror : Clog * (2 * (m : ℝ)) / (n : ℝ) ^ 2 ≤ 1 := by
    have hmreal : (m : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hmK
    calc
      Clog * (2 * (m : ℝ)) / (n : ℝ) ^ 2 =
          (2 * Clog) * (m : ℝ) / (n : ℝ) ^ 2 := by ring
      _ ≤ (2 * Clog) * (K n : ℝ) / (n : ℝ) ^ 2 := by
        gcongr
      _ ≤ 1 / 2 := herrn
      _ ≤ 1 := by norm_num
  have hmatching := fixedTMatchingApproximation_of_log
    hnone hER (by positivity) (by norm_num) hClog0 hsmall hexpsmall
      herror hlog
  simpa only [Clog] using hmatching

end LatinRectangles
