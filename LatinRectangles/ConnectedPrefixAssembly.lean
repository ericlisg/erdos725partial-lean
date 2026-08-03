import LatinRectangles.ExactFixedTDecomposition
import LatinRectangles.ResidualTruncation
import LatinRectangles.ConditionalMainTheorem

/-!
# From the connected prefix identity to the main theorem

This module records the final structural bridge independently of the detailed
alternating-cycle enumeration.  Once the finite connected-prefix identity is
available, it supplies the exact fixed-scale decomposition for every residual
matrix in a sublinear range and hence discharges the sole hypothesis of the
conditional main theorem.
-/

open Filter
open scoped BigOperators Topology

namespace LatinRectangles

/-- The finite identity required from the zero-excess alternating-cycle
sector, stated uniformly in the ambient matrix and cutoff. -/
def UniversalConnectedPrefixIdentity : Prop :=
  ∀ {n R : ℕ} (E : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, ∑ j, E i j = 0) →
    (∀ j, ∑ i, E i j = 0) →
    3 ≤ R →
    ∀ t : ℝ,
      (∑ k ∈ Finset.range R,
          t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1)) =
        connectedPartitionPositiveExcessCutoff E t R +
          ∑ k ∈ Finset.range (R / 2),
            permanentCycleSeriesTerm E t k

/-- The universal finite prefix identity gives the exact fixed-scale error
decomposition for every admissible centered matrix. -/
theorem fixedTErrorDecomposition_of_universalConnectedPrefixIdentity
    (hprefix : UniversalConnectedPrefixIdentity)
    {n R : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) :
    FixedTErrorDecomposition E R := by
  apply fixedTErrorDecomposition_of_connectedPrefixIdentity hp hE
  intro t ht
  exact hprefix E hE.row_sum_zero hE.column_sum_zero hp.R_ge_three t

/-- The universal connected-prefix identity discharges, uniformly, the sole
eventual residual-decomposition hypothesis used downstream. -/
theorem eventualResidualFixedTErrorDecomposition_of_universalConnectedPrefixIdentity
    (hprefix : UniversalConnectedPrefixIdentity)
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    EventualResidualFixedTErrorDecomposition K := by
  have hvalid := eventually_valid_residual_truncation K hK
  filter_upwards [hvalid] with n hvalidn
  intro m hm R
  have hmK : m ≤ K n := (Finset.mem_range.mp hm).le
  obtain ⟨hp, _hthreshold⟩ := hvalidn m hmK
  have hn : 0 < n := hp.n_pos
  have hhalf : 2 * m ≤ n := by
    have hstrong : 32 * (2 * m) ≤ n := by
      exact_mod_cast hp.thirtyTwo_mul_s_le_n
    omega
  have hE : SmallLineNormConditions (residualDeviation R) (2 * (m : ℝ)) 1 :=
    residualDeviation_smallLineNormConditions hn hhalf R
  exact fixedTErrorDecomposition_of_universalConnectedPrefixIdentity
    hprefix hp hE

/-- Unconditional form of the paper's three main uniform conclusions from
the one finite alternating-cycle identity. -/
theorem main_theorem_of_universalConnectedPrefixIdentity
    (hprefix : UniversalConnectedPrefixIdentity)
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε) := by
  exact conditional_main_theorem K hK
    (eventualResidualFixedTErrorDecomposition_of_universalConnectedPrefixIdentity
      hprefix K hK)

end LatinRectangles
