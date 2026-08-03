import LatinRectangles.ConnectedPartitionFormula
import LatinRectangles.MatchingExponential
import LatinRectangles.PositiveExcessTruncation

/-!
# Connected expansion grouped by incidence excess

This file combines the exact analytic matching-cluster identity with the
connected pair-of-partitions formula.  Every finite degree is then grouped
exactly by incidence excess, and the positive-excess part of a finite cutoff
is bounded by the estimates from `PositiveExcess`.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Signed connected contribution at degree `r`, incidence excess `g`, and
activity scale `t⁻¹`. -/
noncomputable def connectedPartitionSignedContribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (r g : ℕ) : ℝ :=
  t⁻¹ ^ r / (r.factorial : ℝ) *
    ∑ ρ : NoSingletonLabelPartition r,
      ∑ σ : NoSingletonLabelPartition r,
        if PartitionPairConnected ρ.1 σ.1 ∧
            incidenceExcess ρ.1 σ.1 = g then
          (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
            partitionContraction E ρ.1 σ.1
        else 0

/-- The signed fixed-excess term is dominated by its absolute counterpart. -/
theorem abs_connectedPartitionSignedContribution_le {n r g : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    |connectedPartitionSignedContribution E t r g| ≤
      connectedPartitionAbsoluteContribution E t r g := by
  classical
  have hscale : 0 ≤ t⁻¹ ^ r / (r.factorial : ℝ) := by positivity
  unfold connectedPartitionSignedContribution
  rw [abs_mul, abs_of_nonneg hscale,
    connectedPartitionAbsoluteContribution]
  apply mul_le_mul_of_nonneg_left _ hscale
  calc
    |∑ ρ : NoSingletonLabelPartition r,
        ∑ σ : NoSingletonLabelPartition r,
          if PartitionPairConnected ρ.1 σ.1 ∧
              incidenceExcess ρ.1 σ.1 = g then
            (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
              partitionContraction E ρ.1 σ.1
          else 0| ≤
      ∑ ρ : NoSingletonLabelPartition r,
        |∑ σ : NoSingletonLabelPartition r,
          if PartitionPairConnected ρ.1 σ.1 ∧
              incidenceExcess ρ.1 σ.1 = g then
            (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
              partitionContraction E ρ.1 σ.1
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ : NoSingletonLabelPartition r,
        ∑ σ : NoSingletonLabelPartition r,
          |if PartitionPairConnected ρ.1 σ.1 ∧
              incidenceExcess ρ.1 σ.1 = g then
            (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
              partitionContraction E ρ.1 σ.1
          else 0| := by
      apply Finset.sum_le_sum
      intro ρ hρ
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hgood : PartitionPairConnected ρ.1 σ.1 ∧
          incidenceExcess ρ.1 σ.1 = g <;> simp [hgood]

private theorem sum_if_noSingletonBlocks_eq_subtype {r : ℕ}
    (f : LabelPartition r → ℝ) :
    (∑ P : LabelPartition r,
        if NoSingletonBlocks P then f P else 0) =
      ∑ P : NoSingletonLabelPartition r, f P.1 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The centered connected coefficient, with the no-singleton conditions
encoded in the indexing types rather than as indicator functions. -/
theorem matchingClusterCoefficient_eq_noSingleton_subtype_sum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    matchingClusterCoefficient E r =
      (1 / (r.factorial : ℝ)) *
        ∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            if PartitionPairConnected ρ.1 σ.1 then
              (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
                partitionContraction E ρ.1 σ.1
            else 0 := by
  rw [matchingClusterCoefficient_eq_noSingleton_connected_sum E hrow hcol]
  congr 1
  let w : LabelPartition r → LabelPartition r → ℝ := fun ρ σ ↦
    (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
      partitionContraction E ρ σ
  calc
    (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          if PartitionPairConnected ρ σ ∧
              NoSingletonBlocks ρ ∧ NoSingletonBlocks σ then
            w ρ σ else 0) =
        ∑ ρ : LabelPartition r,
          if NoSingletonBlocks ρ then
            ∑ σ : LabelPartition r,
              if NoSingletonBlocks σ then
                if PartitionPairConnected ρ σ then w ρ σ else 0
              else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro ρ hρmem
      by_cases hρ : NoSingletonBlocks ρ
      · rw [if_pos hρ]
        apply Finset.sum_congr rfl
        intro σ hσmem
        by_cases hσ : NoSingletonBlocks σ <;> simp [hρ, hσ]
      · simp [hρ]
    _ = ∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : LabelPartition r,
            if NoSingletonBlocks σ then
              if PartitionPairConnected ρ.1 σ then w ρ.1 σ else 0
            else 0 :=
      sum_if_noSingletonBlocks_eq_subtype _
    _ = ∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            if PartitionPairConnected ρ.1 σ.1 then w ρ.1 σ.1 else 0 := by
      apply Finset.sum_congr rfl
      intro ρ hρmem
      exact sum_if_noSingletonBlocks_eq_subtype _
    _ = _ := rfl

/-- At fixed degree, the exact scaled matching cumulant is the finite sum
of its incidence-excess fibres. -/
theorem scaledMatchingClusterCoefficient_eq_sum_incidenceExcess {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    t⁻¹ ^ r * matchingClusterCoefficient E r =
      ∑ g ∈ Finset.range (r + 1),
        connectedPartitionSignedContribution E t r g := by
  classical
  rw [matchingClusterCoefficient_eq_noSingleton_subtype_sum E hrow hcol]
  let w : NoSingletonLabelPartition r →
      NoSingletonLabelPartition r → ℝ := fun ρ σ ↦
    (partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
      partitionContraction E ρ.1 σ.1
  have hgroup :
      (∑ ρ : NoSingletonLabelPartition r,
        ∑ σ : NoSingletonLabelPartition r,
          if PartitionPairConnected ρ.1 σ.1 then w ρ σ else 0) =
        ∑ g ∈ Finset.range (r + 1),
          ∑ ρ : NoSingletonLabelPartition r,
            ∑ σ : NoSingletonLabelPartition r,
              if PartitionPairConnected ρ.1 σ.1 ∧
                  incidenceExcess ρ.1 σ.1 = g then w ρ σ else 0 := by
    symm
    calc
      _ = ∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            ∑ g ∈ Finset.range (r + 1),
              if PartitionPairConnected ρ.1 σ.1 ∧
                  incidenceExcess ρ.1 σ.1 = g then w ρ σ else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        apply Finset.sum_congr rfl
        intro σ hσ
        by_cases hc : PartitionPairConnected ρ.1 σ.1
        · rw [Finset.sum_eq_single (incidenceExcess ρ.1 σ.1)]
          · simp [hc]
          · intro g hg hne
            simp [hne.symm]
          · intro hnot
            exact (hnot (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (by
                unfold incidenceExcess
                omega)))).elim
        · simp [hc]
  unfold connectedPartitionSignedContribution
  rw [← Finset.mul_sum]
  change t⁻¹ ^ r *
      ((1 / (r.factorial : ℝ)) *
        ∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            if PartitionPairConnected ρ.1 σ.1 then w ρ σ else 0) = _
  rw [hgroup]
  ring

/-- The exact connected expansion, grouped first by degree and then by
incidence excess. -/
noncomputable def connectedPartitionExcessSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, ∑ g ∈ Finset.range (k + 2),
    connectedPartitionSignedContribution E t (k + 1) g

/-- The analytic logarithmic identity with every connected coefficient
split into its finite incidence-excess fibres. -/
theorem log_matchingPartition_inv_eq_connectedPartitionExcessSeries
    {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht0 : 0 < t) (ht1 : 1 ≤ t) (hq : 12 * (t⁻¹ * s) < 1) :
    0 < matchingPartition E t⁻¹ ∧
      Real.log (matchingPartition E t⁻¹) =
        connectedPartitionExcessSeries E t := by
  obtain ⟨hpos, hlog⟩ :=
    log_matchingPartition_inv_eq_cluster h hs ht0 ht1 hq
  refine ⟨hpos, hlog.trans ?_⟩
  unfold connectedPartitionExcessSeries
  apply tsum_congr
  intro k
  exact scaledMatchingClusterCoefficient_eq_sum_incidenceExcess E t
    h.row_sum_zero h.column_sum_zero

/-- The part of a finite degree cutoff having strictly positive incidence
excess. -/
noncomputable def connectedPartitionPositiveExcessCutoff {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R - 2),
    ∑ g ∈ Finset.Icc 1 (k + 1),
      connectedPartitionSignedContribution E t (k + 3) g

/-- The signed positive-excess cutoff is dominated exactly by the absolute
cutoff used in `PositiveExcessTruncation`. -/
theorem abs_connectedPartitionPositiveExcessCutoff_le {n R : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 < t) :
    |connectedPartitionPositiveExcessCutoff E t R| ≤
      positiveExcessTruncatedContribution E t R := by
  classical
  unfold connectedPartitionPositiveExcessCutoff
  rw [positiveExcessTruncatedContribution]
  calc
    |∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionSignedContribution E t (k + 3) g| ≤
      ∑ k ∈ Finset.range (R - 2),
        |∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionSignedContribution E t (k + 3) g| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          |connectedPartitionSignedContribution E t (k + 3) g| := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 3) g := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro g hg
      exact abs_connectedPartitionSignedContribution_le E ht

/-- Explicit termwise finite-cutoff bound for the positive-excess sector. -/
theorem abs_connectedPartitionPositiveExcessCutoff_le_explicit {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (ht : 0 < t) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) :
    |connectedPartitionPositiveExcessCutoff E t R| ≤
      ∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          t⁻¹ ^ (k + 3) *
              ((n : ℝ) * s ^ (k + 3 - g - 1) * C₀ ^ (g + 1)) *
            (((k + 3 + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ (k + 3) *
              ((k + 3 : ℕ) : ℝ) ^ (3 * g)) := by
  classical
  unfold connectedPartitionPositiveExcessCutoff
  calc
    |∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionSignedContribution E t (k + 3) g| ≤
      ∑ k ∈ Finset.range (R - 2),
        |∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionSignedContribution E t (k + 3) g| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          |connectedPartitionSignedContribution E t (k + 3) g| := by
      apply Finset.sum_le_sum
      intro k hk
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          t⁻¹ ^ (k + 3) *
              ((n : ℝ) * s ^ (k + 3 - g - 1) * C₀ ^ (g + 1)) *
            (((k + 3 + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ (k + 3) *
              ((k + 3 : ℕ) : ℝ) ^ (3 * g)) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro g hg
      exact (abs_connectedPartitionSignedContribution_le E ht).trans
        (connectedPartitionAbsoluteContribution_le
          (show 1 ≤ k + 3 by omega) ht hE hs hC₀)

/-- The signed positive-excess cutoff inherits the paper's uniform
`O(s / n²)` estimate. -/
theorem abs_connectedPartitionPositiveExcessCutoff_le_truncation {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hthreshold : 72 * max 1 C₀ * (R : ℝ) ^ 3 ≤ (n : ℝ)) :
    |connectedPartitionPositiveExcessCutoff E t R| ≤
      positiveExcessTruncationConstant C₀ * s / (n : ℝ) ^ 2 := by
  have ht0 : 0 < t :=
    lt_of_lt_of_le (div_pos hp.n_real_pos (by norm_num)) ht
  exact (abs_connectedPartitionPositiveExcessCutoff_le E ht0).trans
    (positiveExcessTruncatedContribution_le hp hE hC₀ ht hthreshold)

end LatinRectangles
