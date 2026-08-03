import LatinRectangles.ZeroExcessCycleContribution
import LatinRectangles.ConnectedPrefixAssembly

/-!
# Exact finite connected-prefix identity

The connected partition expansion is separated here into its zero-excess
alternating-cycle sector and its strictly positive-excess sector.  This is
the final finite combinatorial identity required by the fixed-scale error
assembly.
-/

open scoped BigOperators

namespace LatinRectangles

private theorem incidenceExcess_le_sub_two_of_pos {r : ℕ} (hr : 0 < r)
    (P Q : LabelPartition r) :
    incidenceExcess P Q ≤ r - 2 := by
  let x : Fin r := ⟨0, hr⟩
  have hP : 0 < Fintype.card ↑P.parts :=
    Fintype.card_pos_iff.mpr ⟨partitionBlock P x⟩
  have hQ : 0 < Fintype.card ↑Q.parts :=
    Fintype.card_pos_iff.mpr ⟨partitionBlock Q x⟩
  unfold incidenceExcess
  omega

private theorem connectedPartitionSignedContribution_eq_zero_of_excess_gt
    {n r g : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hr : 0 < r) (hg : r - 2 < g) :
    connectedPartitionSignedContribution E t r g = 0 := by
  classical
  unfold connectedPartitionSignedContribution
  suffices hsum :
      (∑ P : NoSingletonLabelPartition r,
        ∑ Q : NoSingletonLabelPartition r,
          if PartitionPairConnected P.1 Q.1 ∧
              incidenceExcess P.1 Q.1 = g then
            (partitionMobius P.1 : ℝ) * (partitionMobius Q.1 : ℝ) *
              partitionContraction E P.1 Q.1
          else 0) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro P hP
  apply Finset.sum_eq_zero
  intro Q hQ
  have hnot : ¬ (PartitionPairConnected P.1 Q.1 ∧
      incidenceExcess P.1 Q.1 = g) := by
    intro hgood
    have hle := incidenceExcess_le_sub_two_of_pos hr P.1 Q.1
    omega
  rw [if_neg hnot]

private theorem sum_incidenceExcess_eq_zero_add_positive {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hr : 0 < r) :
    (∑ g ∈ Finset.range (r + 1),
        connectedPartitionSignedContribution E t r g) =
      connectedPartitionSignedContribution E t r 0 +
        ∑ g ∈ Finset.Icc 1 (r - 2),
          connectedPartitionSignedContribution E t r g := by
  classical
  let S : Finset ℕ := insert 0 (Finset.Icc 1 (r - 2))
  have hsubset : S ⊆ Finset.range (r + 1) := by
    intro g hg
    simp only [S, Finset.mem_insert, Finset.mem_Icc] at hg
    rcases hg with rfl | hg
    · simp
    · exact Finset.mem_range.mpr (by omega)
  have hsum :
      (∑ g ∈ S, connectedPartitionSignedContribution E t r g) =
        ∑ g ∈ Finset.range (r + 1),
          connectedPartitionSignedContribution E t r g := by
    apply Finset.sum_subset hsubset
    intro g hgrange hgS
    have hg0 : g ≠ 0 := by
      intro h
      subst g
      exact hgS (by simp [S])
    have hgnot : g ∉ Finset.Icc 1 (r - 2) := by
      intro hg
      exact hgS (by simp [S, hg])
    have hgt : r - 2 < g := by
      have hgpos : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
      simp only [Finset.mem_Icc, hgpos, true_and] at hgnot
      omega
    exact connectedPartitionSignedContribution_eq_zero_of_excess_gt
      E t hr hgt
  rw [← hsum]
  change (∑ g ∈ insert 0 (Finset.Icc 1 (r - 2)),
      connectedPartitionSignedContribution E t r g) = _
  rw [Finset.sum_insert (by simp)]

private theorem sum_positive_incidenceExcess_eq_cutoff {n R : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hR : 3 ≤ R) :
    (∑ k ∈ Finset.range R,
        ∑ g ∈ Finset.Icc 1 (k + 1 - 2),
          connectedPartitionSignedContribution E t (k + 1) g) =
      connectedPartitionPositiveExcessCutoff E t R := by
  let f : ℕ → ℝ := fun k ↦
    ∑ g ∈ Finset.Icc 1 (k + 1 - 2),
      connectedPartitionSignedContribution E t (k + 1) g
  have hRsplit : R = 2 + (R - 2) := by omega
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  change (∑ k ∈ Finset.range R, f k) = _
  calc
    (∑ k ∈ Finset.range R, f k) =
        ∑ k ∈ Finset.range (2 + (R - 2)), f k := by rw [← hRsplit]
    _ = (∑ k ∈ Finset.range 2, f k) +
          ∑ k ∈ Finset.range (R - 2), f (2 + k) := by
        rw [Finset.sum_range_add]
    _ = ∑ k ∈ Finset.range (R - 2), f (2 + k) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          hf0, hf1, add_zero]
    _ = connectedPartitionPositiveExcessCutoff E t R := by
      unfold connectedPartitionPositiveExcessCutoff
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [f]
      apply Finset.sum_congr
      · ext g
        simp only [Finset.mem_Icc]
        omega
      · intro g hg
        rw [show 2 + k + 1 = k + 3 by omega]

/-- The exact finite connected-prefix identity: zero excess is the retained
determinant-cycle prefix, and positive excess is the signed cutoff. -/
theorem connectedPrefixIdentity {n R : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0)
    (hR : 3 ≤ R) (t : ℝ) :
    (∑ k ∈ Finset.range R,
        t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1)) =
      connectedPartitionPositiveExcessCutoff E t R +
        ∑ k ∈ Finset.range (R / 2), permanentCycleSeriesTerm E t k := by
  calc
    (∑ k ∈ Finset.range R,
        t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1)) =
      ∑ k ∈ Finset.range R,
        ∑ g ∈ Finset.range (k + 2),
          connectedPartitionSignedContribution E t (k + 1) g := by
        apply Finset.sum_congr rfl
        intro k hk
        exact scaledMatchingClusterCoefficient_eq_sum_incidenceExcess
          E t hrow hcol
    _ = (∑ k ∈ Finset.range R,
          connectedPartitionSignedContribution E t (k + 1) 0) +
        ∑ k ∈ Finset.range R,
          ∑ g ∈ Finset.Icc 1 (k + 1 - 2),
            connectedPartitionSignedContribution E t (k + 1) g := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      exact sum_incidenceExcess_eq_zero_add_positive E t (Nat.succ_pos k)
    _ = _ := by
      rw [sum_connectedPartitionSignedContribution_zero_eq_cycleSeries,
        sum_positive_incidenceExcess_eq_cutoff E t hR]
      ring

/-- The universal prefix identity needed by the unconditional fixed-scale
and enumeration assembly. -/
theorem universalConnectedPrefixIdentity : UniversalConnectedPrefixIdentity := by
  intro n R E hrow hcol hR t
  exact connectedPrefixIdentity E hrow hcol hR t

/-- Every admissible centered matrix has the exact fixed-scale decomposition
with no remaining hypotheses. -/
theorem fixedTErrorDecomposition {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) :
    FixedTErrorDecomposition E R :=
  fixedTErrorDecomposition_of_universalConnectedPrefixIdentity
    universalConnectedPrefixIdentity hp hE

end LatinRectangles
