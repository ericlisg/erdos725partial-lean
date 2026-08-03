import LatinRectangles.ConnectedPartitionFormula

/-!
# Fixed-scale connected-partition identity

This file rewrites the analytic fixed-`t` matching-cluster formula in the
paper's exact connected pair-of-partitions language.  All analytic
convergence and positivity statements come from `MatchingExponential`;
the coefficient identification comes from `ConnectedPartitionFormula`.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The convergent connected pair-of-partitions series at activity `z`. -/
noncomputable def connectedPartitionClusterSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ (k + 1) * connectedPartitionCoefficient E (k + 1)

/-- The tail after retaining connected coefficients through degree `N`. -/
noncomputable def connectedPartitionClusterTail {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) (N : ℕ) : ℝ :=
  ∑' k : ℕ,
    z ^ (N + k + 1) * connectedPartitionCoefficient E (N + k + 1)

/-- Exact fixed-`t` logarithmic identity in connected-partition form. -/
theorem log_matchingPartition_inv_eq_connectedPartitionCluster {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht0 : 0 < t) (ht1 : 1 ≤ t) (hq : 12 * (t⁻¹ * s) < 1) :
    0 < matchingPartition E t⁻¹ ∧
      Real.log (matchingPartition E t⁻¹) =
        connectedPartitionClusterSeries E t⁻¹ := by
  obtain ⟨hpos, hlog⟩ := log_matchingPartition_inv_eq_cluster
    h hs ht0 ht1 hq
  refine ⟨hpos, hlog.trans ?_⟩
  unfold connectedPartitionClusterSeries
  apply tsum_congr
  intro k
  rw [matchingClusterCoefficient_eq_connectedPartitionCoefficient]

/-- At every scale `t ≥ n/2`, the standard small-line hypothesis gives
the exact connected-partition logarithm and its explicit geometric tail. -/
theorem fixedT_connectedPartition_identity_and_tail {n N : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 2 ≤ n) (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hsmall : 32 * s ≤ (n : ℝ)) (ht : (n : ℝ) / 2 ≤ t) :
    0 < matchingPartition E t⁻¹ ∧
      Real.log (matchingPartition E t⁻¹) =
        connectedPartitionClusterSeries E t⁻¹ ∧
      |connectedPartitionClusterTail E t⁻¹ N| ≤
        6 * (|t⁻¹| * (n : ℝ) * s) * (6 * |t⁻¹| * s) ^ N := by
  obtain ⟨hpos, hlog, htail⟩ :=
    fixedT_log_cluster_identity_and_tail (N := N) hn h hs hsmall ht
  refine ⟨hpos, ?_, ?_⟩
  · rw [hlog]
    unfold connectedPartitionClusterSeries
    apply tsum_congr
    intro k
    rw [matchingClusterCoefficient_eq_connectedPartitionCoefficient]
  · unfold connectedPartitionClusterTail
    convert htail using 1
    apply congrArg abs
    apply tsum_congr
    intro k
    rw [matchingClusterCoefficient_eq_connectedPartitionCoefficient]

/-- The centered fixed-`t` logarithm can be written directly as a series
of no-singleton connected partition-pair contractions. -/
theorem log_matchingPartition_inv_eq_noSingleton_connected_series {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht0 : 0 < t) (ht1 : 1 ≤ t) (hq : 12 * (t⁻¹ * s) < 1) :
    Real.log (matchingPartition E t⁻¹) =
      ∑' k : ℕ, t⁻¹ ^ (k + 1) *
        ((1 / ((k + 1).factorial : ℝ)) *
          ∑ ρ : LabelPartition (k + 1),
            ∑ σ : LabelPartition (k + 1),
              if PartitionPairConnected ρ σ ∧
                  NoSingletonBlocks ρ ∧ NoSingletonBlocks σ then
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  partitionContraction E ρ σ
              else 0) := by
  have hlog := (log_matchingPartition_inv_eq_cluster
    h hs ht0 ht1 hq).2
  rw [hlog]
  apply tsum_congr
  intro k
  rw [matchingClusterCoefficient_eq_noSingleton_connected_sum E
    h.row_sum_zero h.column_sum_zero]

end LatinRectangles
