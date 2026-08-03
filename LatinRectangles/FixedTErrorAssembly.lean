import LatinRectangles.PositiveExcessTruncation
import LatinRectangles.CycleTail
import LatinRectangles.TruncationExistence
import LatinRectangles.PermanentApproximation

/-!
# Assembly of the fixed-scale logarithmic error

Once the exact connected expansion has isolated its positive-excess part,
the remaining work is purely arithmetic: add the positive-excess estimate,
the analytic cluster tail, and the determinant-cycle tail.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The exact signed decomposition supplied by the combinatorial part of
the proof, uniformly for every `t ≥ n/2` at the standard cutoff. -/
def FixedTErrorDecomposition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (R : ℕ) : Prop :=
  ∀ t : ℝ, (n : ℝ) / 2 ≤ t →
    ∃ P : ℝ,
      Real.log (matchingPartition E t⁻¹) - permanentEigenPotential E t =
        P +
          (∑' k : ℕ,
            t⁻¹ ^ (R + k + 1) *
              matchingClusterCoefficient E (R + k + 1)) -
          (∑' k : ℕ, permanentCycleSeriesTerm E t (R / 2 + k)) ∧
      |P| ≤ positiveExcessTruncatedContribution E t R

/-- Arithmetic assembly of the three fixed-`t` errors at the paper's
standard logarithmic cutoff. -/
theorem fixedT_log_error_assembly {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t P : ℝ}
    (hp : ValidTruncationParameters n s (standardTruncationOrder n))
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hthreshold :
      72 * max 1 C₀ * (standardTruncationOrder n : ℝ) ^ 3 ≤ (n : ℝ))
    (hidentity :
      Real.log (matchingPartition E t⁻¹) - permanentEigenPotential E t =
        P +
          (∑' k : ℕ,
            t⁻¹ ^ (standardTruncationOrder n + k + 1) *
              matchingClusterCoefficient E
                (standardTruncationOrder n + k + 1)) -
          (∑' k : ℕ,
            permanentCycleSeriesTerm E t
              (standardTruncationOrder n / 2 + k)))
    (hP : |P| ≤ positiveExcessTruncatedContribution E t
      (standardTruncationOrder n)) :
    |Real.log (matchingPartition E t⁻¹) - permanentEigenPotential E t| ≤
      (positiveExcessTruncationConstant C₀ + 96 + 4 * C₀) * s /
        (n : ℝ) ^ 2 := by
  have hpositive := positiveExcessTruncatedContribution_le
    hp hE hC₀ ht hthreshold
  have hP' : |P| ≤
      positiveExcessTruncationConstant C₀ * s / (n : ℝ) ^ 2 :=
    hP.trans hpositive
  have hcluster := matchingClusterSeries_tail_le_standard hp hE ht
  have hcycle := tsum_permanentCycleSeriesTerm_tail_le_clusterCutoff
    hp hE hC₀ ht
  rw [hidentity]
  calc
    |P +
        (∑' k : ℕ,
          t⁻¹ ^ (standardTruncationOrder n + k + 1) *
            matchingClusterCoefficient E
              (standardTruncationOrder n + k + 1)) -
        (∑' k : ℕ,
          permanentCycleSeriesTerm E t
            (standardTruncationOrder n / 2 + k))| ≤
      |P| +
        |∑' k : ℕ,
          t⁻¹ ^ (standardTruncationOrder n + k + 1) *
            matchingClusterCoefficient E
              (standardTruncationOrder n + k + 1)| +
        |∑' k : ℕ,
          permanentCycleSeriesTerm E t
            (standardTruncationOrder n / 2 + k)| := by
      rw [sub_eq_add_neg]
      calc
        |P +
            (∑' k : ℕ,
              t⁻¹ ^ (standardTruncationOrder n + k + 1) *
                matchingClusterCoefficient E
                  (standardTruncationOrder n + k + 1)) +
            -(∑' k : ℕ,
              permanentCycleSeriesTerm E t
                (standardTruncationOrder n / 2 + k))| ≤
          |P +
            (∑' k : ℕ,
              t⁻¹ ^ (standardTruncationOrder n + k + 1) *
                matchingClusterCoefficient E
                  (standardTruncationOrder n + k + 1))| +
            |-(∑' k : ℕ,
              permanentCycleSeriesTerm E t
                (standardTruncationOrder n / 2 + k))| := abs_add_le _ _
        _ = |P +
            (∑' k : ℕ,
              t⁻¹ ^ (standardTruncationOrder n + k + 1) *
                matchingClusterCoefficient E
                  (standardTruncationOrder n + k + 1))| +
            |∑' k : ℕ,
              permanentCycleSeriesTerm E t
                (standardTruncationOrder n / 2 + k)| := by rw [abs_neg]
        _ ≤ |P| +
            |∑' k : ℕ,
              t⁻¹ ^ (standardTruncationOrder n + k + 1) *
                matchingClusterCoefficient E
                  (standardTruncationOrder n + k + 1)| +
            |∑' k : ℕ,
              permanentCycleSeriesTerm E t
                (standardTruncationOrder n / 2 + k)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ positiveExcessTruncationConstant C₀ * s / (n : ℝ) ^ 2 +
          96 * s / (n : ℝ) ^ 2 +
          4 * C₀ * s / (n : ℝ) ^ 2 :=
      add_le_add (add_le_add hP' hcluster) hcycle
    _ = (positiveExcessTruncationConstant C₀ + 96 + 4 * C₀) * s /
          (n : ℝ) ^ 2 := by ring

/-- The assembled decomposition supplies exactly the logarithmic fixed-scale
interface consumed by `PermanentApproximation`. -/
theorem fixedTLogApproximation_of_errorDecomposition {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hp : ValidTruncationParameters n s (standardTruncationOrder n))
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (hthreshold :
      72 * max 1 C₀ * (standardTruncationOrder n : ℝ) ^ 3 ≤ (n : ℝ))
    (hdecomp : FixedTErrorDecomposition E (standardTruncationOrder n)) :
    FixedTLogApproximation E s
      (positiveExcessTruncationConstant C₀ + 96 + 4 * C₀) := by
  intro t ht
  have hpos := (fixedT_log_cluster_identity_and_tail
    (N := standardTruncationOrder n) hp.n_ge_two hE hp.s_nonneg
      hp.thirtyTwo_mul_s_le_n ht).1
  obtain ⟨P, hidentity, hP⟩ := hdecomp t ht
  refine ⟨hpos, ?_⟩
  exact fixedT_log_error_assembly hp hE hC₀ ht hthreshold hidentity hP

end LatinRectangles
