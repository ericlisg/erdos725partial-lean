import LatinRectangles.ConnectedExcessExpansion
import LatinRectangles.FixedTErrorAssembly

/-!
# Exact fixed-scale decomposition from the finite prefix identity

This module isolates the analytic bookkeeping needed by
`FixedTErrorDecomposition`.  The sole combinatorial input is the exact
finite-prefix identity: the retained matching-cluster terms split into the
signed positive-excess cutoff and the retained determinant-cycle terms.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Once the finite connected-prefix identity is known, the two convergent
series split at exactly the indices required by `FixedTErrorDecomposition`.
The hypothesis `hprefix` is the finite zero-excess cycle resummation; all
infinite-series and tail bookkeeping is discharged here. -/
theorem fixedTErrorDecomposition_of_connectedPrefixIdentity {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀)
    (hprefix : ∀ t : ℝ, (n : ℝ) / 2 ≤ t →
      (∑ k ∈ Finset.range R,
          t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1)) =
        connectedPartitionPositiveExcessCutoff E t R +
          ∑ k ∈ Finset.range (R / 2),
            permanentCycleSeriesTerm E t k) :
    FixedTErrorDecomposition E R := by
  intro t ht
  let f : ℕ → ℝ := fun k ↦
    t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1)
  let c : ℕ → ℝ := fun k ↦ permanentCycleSeriesTerm E t k
  have ht0 : 0 < t := hp.t_pos ht
  have hq : 6 * |t⁻¹| * s < 1 :=
    lt_of_le_of_lt (hp.matching_ratio_le_half ht) (by norm_num)
  have habsolute :=
    summable_absoluteMatchingClusterTerm hE hp.s_nonneg t⁻¹ hq
  have hf : Summable f := by
    apply habsolute.of_norm_bounded
    intro k
    dsimp only [f]
    simpa only [Real.norm_eq_abs] using
      (abs_scaled_matchingClusterCoefficient_le
        (r := k + 1) E t⁻¹)
  have hfsplit :
      (∑ k ∈ Finset.range R, f k) +
          ∑' k : ℕ, f (k + R) = ∑' k : ℕ, f k :=
    hf.sum_add_tsum_nat_add R
  have hcycleRadius : s ^ 2 / t ^ 2 < 1 :=
    lt_of_le_of_lt (cycleRadius_le_one_div_256 hp ht) (by norm_num)
  have hcHas : HasSum c (permanentEigenPotential E t) := by
    simpa only [c] using
      (hasSum_permanentCycleSeriesTerm_of_smallLine
        hE hp.s_nonneg ht0 hcycleRadius)
  have hcsplit :
      (∑ k ∈ Finset.range (R / 2), c k) +
          ∑' k : ℕ, c (k + R / 2) = ∑' k : ℕ, c k :=
    hcHas.summable.sum_add_tsum_nat_add (R / 2)
  have hlog := fixedT_log_cluster_identity_and_tail
    (N := R) hp.n_ge_two hE hp.s_nonneg hp.thirtyTwo_mul_s_le_n ht
  refine ⟨connectedPartitionPositiveExcessCutoff E t R, ?_,
    abs_connectedPartitionPositiveExcessCutoff_le E ht0⟩
  have hprefix' :
      (∑ k ∈ Finset.range R, f k) =
        connectedPartitionPositiveExcessCutoff E t R +
          ∑ k ∈ Finset.range (R / 2), c k := by
    simpa only [f, c] using hprefix t ht
  have hclusterSplit :
      (∑' k : ℕ, f k) =
        (∑ k ∈ Finset.range R, f k) +
          ∑' k : ℕ,
            t⁻¹ ^ (R + k + 1) *
              matchingClusterCoefficient E (R + k + 1) := by
    rw [← hfsplit]
    congr 1
    apply tsum_congr
    intro k
    dsimp only [f]
    congr 2 <;> omega
  have hcycleSplit :
      permanentEigenPotential E t =
        (∑ k ∈ Finset.range (R / 2), c k) +
          ∑' k : ℕ, permanentCycleSeriesTerm E t (R / 2 + k) := by
    rw [← hcHas.tsum_eq, ← hcsplit]
    congr 1
    apply tsum_congr
    intro k
    dsimp only [c]
    rw [Nat.add_comm]
  rw [hlog.2.1]
  change (∑' k : ℕ, f k) - permanentEigenPotential E t = _
  rw [hclusterSplit, hcycleSplit, hprefix']
  ring

end LatinRectangles
