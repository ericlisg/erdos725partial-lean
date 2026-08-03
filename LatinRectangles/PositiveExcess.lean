import LatinRectangles.PartitionPairWeight

/-!
# Absolute connected contributions at fixed incidence excess

This combines the finite partition-weight estimate with the spanning-tree
contraction bound.  It is the positive-excess estimate used in the fixed
scale matching expansion.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The absolute connected partition contribution at degree `r`, excess
`g`, and inverse scale `t⁻¹`. -/
noncomputable def connectedPartitionAbsoluteContribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (r g : ℕ) : ℝ :=
  t⁻¹ ^ r / (r.factorial : ℝ) *
    ∑ ρ : NoSingletonLabelPartition r,
      ∑ σ : NoSingletonLabelPartition r,
        if PartitionPairConnected ρ.1 σ.1 ∧
            incidenceExcess ρ.1 σ.1 = g then
          |(partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
            partitionContraction E ρ.1 σ.1|
        else 0

theorem connectedPartitionAbsoluteContribution_nonneg {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t)
    (r g : ℕ) :
    0 ≤ connectedPartitionAbsoluteContribution E t r g := by
  rw [connectedPartitionAbsoluteContribution]
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro ρ hρ
    apply Finset.sum_nonneg
    intro σ hσ
    split_ifs <;> positivity

/-- Uniformly bound every connected contraction in a fixed excess fibre. -/
theorem connectedPartitionContractionWeight_le {n r g : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hE : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) :
    (∑ ρ : NoSingletonLabelPartition r,
      ∑ σ : NoSingletonLabelPartition r,
        if PartitionPairConnected ρ.1 σ.1 ∧
            incidenceExcess ρ.1 σ.1 = g then
          |(partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
            partitionContraction E ρ.1 σ.1|
        else 0) ≤
      ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        partitionPairMobiusWeight r g := by
  rw [partitionPairMobiusWeight, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ hσ
  by_cases hgood : PartitionPairConnected ρ.1 σ.1 ∧
      incidenceExcess ρ.1 σ.1 = g
  · rw [if_pos hgood]
    have hcontract := abs_partitionContraction_le hE hs hC₀
      ρ.1 σ.1 hgood.1 ρ.2 σ.2
    have hvertices : Fintype.card ↥ρ.1.parts +
        Fintype.card ↥σ.1.parts - 1 = r - g - 1 := by
      have hadd := incidenceExcess_add_card_parts ρ.1 σ.1 ρ.2 σ.2
      rw [hgood.2] at hadd
      omega
    rw [hvertices, hgood.2] at hcontract
    rw [abs_mul, abs_mul]
    calc
      |(partitionMobius ρ.1 : ℝ)| * |(partitionMobius σ.1 : ℝ)| *
          |partitionContraction E ρ.1 σ.1| ≤
        |(partitionMobius ρ.1 : ℝ)| * |(partitionMobius σ.1 : ℝ)| *
          ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) := by
        gcongr
      _ = ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
          (if incidenceExcess ρ.1 σ.1 = g then
            |(partitionMobius ρ.1 : ℝ)| * |(partitionMobius σ.1 : ℝ)|
          else 0) := by
        rw [if_pos hgood.2]
        ring
  · rw [if_neg hgood]
    positivity

/-- Fixed degree/excess estimate after the activity scale is inserted. -/
theorem connectedPartitionAbsoluteContribution_le {n r g : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t)
    (hE : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) :
    connectedPartitionAbsoluteContribution E t r g ≤
      t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
          (r : ℝ) ^ (3 * g)) := by
  have hraw := connectedPartitionContractionWeight_le hE hs hC₀
    (r := r) (g := g)
  have hpair := normalized_partitionPairMobiusWeight_le (r := r) (g := g) hr
  rw [connectedPartitionAbsoluteContribution]
  calc
    t⁻¹ ^ r / (r.factorial : ℝ) *
        (∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            if PartitionPairConnected ρ.1 σ.1 ∧
                incidenceExcess ρ.1 σ.1 = g then
              |(partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
                partitionContraction E ρ.1 σ.1|
            else 0) ≤
      t⁻¹ ^ r / (r.factorial : ℝ) *
        (((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
          partitionPairMobiusWeight r g) := by
      gcongr
    _ = t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (partitionPairMobiusWeight r g / (r.factorial : ℝ)) := by ring
    _ ≤ t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
          (r : ℝ) ^ (3 * g)) := by
      gcongr

end LatinRectangles
