import LatinRectangles.HardCoreExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The matching polymer model

This file specializes the exact hard-core expansion to cells of a square
matrix.  Incompatibility means sharing either matrix coordinate.
-/

open scoped BigOperators

namespace LatinRectangles

/-- A polymer in the matching gas is a matrix cell. -/
abbrev MatchingCell (n : ℕ) := Fin n × Fin n

/-- Two cells are incompatible exactly when they share a row or a column.
In particular, every cell is incompatible with itself. -/
def matchingCellIncompatible {n : ℕ}
    (p q : MatchingCell n) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2

theorem matchingCellIncompatible_symmetric {n : ℕ} :
    Symmetric (@matchingCellIncompatible n) := by
  intro p q h
  exact h.elim (fun hrow ↦ Or.inl hrow.symm)
    (fun hcol ↦ Or.inr hcol.symm)

/-- Matrix activity attached to a matching cell. -/
def matchingCellActivity {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) (p : MatchingCell n) : ℝ :=
  z * E p.1 p.2

/-- A tuple of cells has no incompatibility edge iff both coordinate maps
are injective. -/
theorem tupleRelationGraph_matching_eq_bot_iff {n r : ℕ}
    (x : Fin r → MatchingCell n) :
    tupleRelationGraph matchingCellIncompatible
        matchingCellIncompatible_symmetric x = ⊥ ↔
      Function.Injective (fun i ↦ (x i).1) ∧
        Function.Injective (fun i ↦ (x i).2) := by
  constructor
  · intro hbot
    rw [SimpleGraph.eq_bot_iff_forall_not_adj] at hbot
    constructor
    · intro i j hij
      by_contra hne
      exact hbot i j ⟨hne, Or.inl hij⟩
    · intro i j hij
      by_contra hne
      exact hbot i j ⟨hne, Or.inr hij⟩
  · rintro ⟨hrow, hcol⟩
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    intro i j hadj
    rw [tupleRelationGraph_adj] at hadj
    rcases hadj.2 with h | h
    · exact hadj.1 (hrow h)
    · exact hadj.1 (hcol h)

/-- Ordered pairs of injective coordinate maps, with their matrix weight.
This is the ordered matching coefficient before division by `r!`. -/
noncomputable def orderedMatchingSum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ f : Fin r → Fin n,
    ∑ g : Fin r → Fin n,
      if Function.Injective f ∧ Function.Injective g then
        ∏ i, E (f i) (g i)
      else 0

/-- The size-`r` coefficient in the direct partial-injection presentation
of the matching polynomial. -/
noncomputable def matchingSubsetCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ∑ f : ↑S → Fin n,
      if Function.Injective f then partialInjectionWeight E S f else 0

/-- Exact grouping of the direct matching polynomial by matching size. -/
theorem directMatchingPartition_eq_sum_matchingSubsetCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    directMatchingPartition E z =
      ∑ r ∈ Finset.range (n + 1), z ^ r * matchingSubsetCoefficient E r := by
  classical
  rw [directMatchingPartition, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro r hr
  rw [matchingSubsetCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
  rw [hcard, Finset.mul_sum]

/-- The matching hard-core moment is homogeneous in `z`; its coefficient is
the ordered sum over pairs of injective coordinate maps. -/
theorem hardCoreMoment_matching_eq {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    hardCoreMoment matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E z) r =
      z ^ r * orderedMatchingSum (r := r) E := by
  classical
  let ex := Equiv.arrowProdEquivProdArrow (Fin r)
    (fun _ ↦ Fin n) (fun _ ↦ Fin n)
  unfold hardCoreMoment orderedMatchingSum
  calc
    (∑ x : Fin r → MatchingCell n,
        if tupleRelationGraph matchingCellIncompatible
            matchingCellIncompatible_symmetric x = ⊥ then
          ∏ i, matchingCellActivity E z (x i)
        else 0) =
      ∑ p : (Fin r → Fin n) × (Fin r → Fin n),
        if Function.Injective p.1 ∧ Function.Injective p.2 then
          z ^ r * ∏ i, E (p.1 i) (p.2 i)
        else 0 := by
      apply Fintype.sum_equiv ex
      intro x
      have hcompat := tupleRelationGraph_matching_eq_bot_iff x
      by_cases h : Function.Injective (fun i ↦ (x i).1) ∧
          Function.Injective (fun i ↦ (x i).2)
      · rw [if_pos (hcompat.mpr h), if_pos]
        · unfold matchingCellActivity
          rw [Finset.prod_mul_distrib]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          apply congrArg (fun q : ℝ ↦ z ^ r * q)
          apply Finset.prod_congr rfl
          intro i hi
          rfl
        · simpa [ex, Equiv.arrowProdEquivProdArrow] using h
      · rw [if_neg (fun hh ↦ h (hcompat.mp hh)), if_neg]
        simpa [ex, Equiv.arrowProdEquivProdArrow] using h
    _ = ∑ f : Fin r → Fin n,
        ∑ g : Fin r → Fin n,
          if Function.Injective f ∧ Function.Injective g then
            z ^ r * ∏ i, E (f i) (g i)
          else 0 := by
      exact Fintype.sum_prod_type _
    _ = z ^ r *
        ∑ f : Fin r → Fin n,
          ∑ g : Fin r → Fin n,
            if Function.Injective f ∧ Function.Injective g then
              ∏ i, E (f i) (g i)
            else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      by_cases hfg : Function.Injective f ∧ Function.Injective g <;>
        simp [hfg]

/-- The total absolute cell activity. -/
noncomputable def matchingTotalActivity {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  ∑ p : MatchingCell n, |matchingCellActivity E z p|

theorem matchingTotalActivity_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (z : ℝ) :
    matchingTotalActivity E z ≤ |z| * (n : ℝ) * s := by
  unfold matchingTotalActivity matchingCellActivity
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin n, ∑ j : Fin n, |z * E i j|) =
        ∑ i : Fin n, |z| * ∑ j : Fin n, |E i j| := by
      apply Finset.sum_congr rfl
      intro i hi
      simp_rw [abs_mul]
      rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin n, |z| * s := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (h.row_l1_le i) (abs_nonneg z)
    _ = |z| * (n : ℝ) * s := by
      simp
      ring

/-- The absolute activity in the incompatibility neighbourhood of one cell
is controlled by one row sum plus one column sum. -/
theorem matchingNeighbourActivity_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (z : ℝ)
    (p : MatchingCell n) :
    relationNeighbourActivity matchingCellIncompatible
        (fun q ↦ |matchingCellActivity E z q|) p ≤
      2 * |z| * s := by
  classical
  unfold relationNeighbourActivity matchingCellActivity
  rw [Fintype.sum_prod_type]
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        if matchingCellIncompatible (i, j) p then |z * E i j| else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i = p.1 then |z * E i j| else 0) +
          if j = p.2 then |z * E i j| else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hir : i = p.1
      · simp [matchingCellIncompatible, hir]
        positivity
      · by_cases hjc : j = p.2
        · simp [matchingCellIncompatible, hir, hjc]
        · simp [matchingCellIncompatible, hir, hjc]
    _ = (∑ j : Fin n, |z * E p.1 j|) +
        ∑ i : Fin n, |z * E i p.2| := by
      simp only [Finset.sum_add_distrib]
      simp
    _ = |z| * (∑ j : Fin n, |E p.1 j|) +
        |z| * (∑ i : Fin n, |E i p.2|) := by
      simp_rw [abs_mul]
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ |z| * s + |z| * s := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h.row_l1_le p.1) (abs_nonneg z))
        (mul_le_mul_of_nonneg_left (h.column_l1_le p.2) (abs_nonneg z))
    _ = 2 * |z| * s := by ring

/-- Explicit geometric majorant for the matching-gas cluster term. -/
theorem absoluteMatchingClusterTerm_le {n r : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (z : ℝ) (hr : 1 ≤ r) :
    absoluteClusterTerm matchingCellIncompatible
        matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E z p|) r ≤
      3 * (|z| * (n : ℝ) * s) * (6 * |z| * s) ^ (r - 1) := by
  have hbound := absoluteClusterTerm_le_geometric
    matchingCellIncompatible matchingCellIncompatible_symmetric
    (fun p ↦ |matchingCellActivity E z p|)
    (W := |z| * (n : ℝ) * s) (Δ := 2 * |z| * s)
    (fun p ↦ abs_nonneg _)
    (matchingTotalActivity_le h z)
    (matchingNeighbourActivity_le h z)
    (by positivity) hr
  simpa only [show 3 * (2 * |z| * s) = 6 * |z| * s by ring] using hbound

theorem summable_absoluteMatchingClusterTerm {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (z : ℝ) (hq : 6 * |z| * s < 1) :
    Summable (fun r : ℕ ↦
      absoluteClusterTerm matchingCellIncompatible
        matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E z p|) (r + 1)) := by
  apply summable_absoluteClusterTerm matchingCellIncompatible
    matchingCellIncompatible_symmetric
    (fun p ↦ |matchingCellActivity E z p|)
    (W := |z| * (n : ℝ) * s) (Δ := 2 * |z| * s)
  · intro p
    exact abs_nonneg _
  · exact matchingTotalActivity_le h z
  · exact matchingNeighbourActivity_le h z
  · positivity
  · simpa only [show 3 * (2 * |z| * s) = 6 * |z| * s by ring] using hq

/-- Infinite matching-cluster tail, with the elementary absolute constant
from `ClusterBounds`. -/
theorem tsum_absoluteMatchingClusterTerm_tail_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (z : ℝ) (hqhalf : 6 * |z| * s ≤ (1 / 2 : ℝ)) (N : ℕ) :
    (∑' k : ℕ,
      absoluteClusterTerm matchingCellIncompatible
        matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E z p|) (N + k + 1)) ≤
      6 * (|z| * (n : ℝ) * s) * (6 * |z| * s) ^ N := by
  have htail := tsum_absoluteClusterTerm_tail_le
    matchingCellIncompatible matchingCellIncompatible_symmetric
    (fun p ↦ |matchingCellActivity E z p|)
    (W := |z| * (n : ℝ) * s) (Δ := 2 * |z| * s)
    (fun p ↦ abs_nonneg _)
    (matchingTotalActivity_le h z)
    (matchingNeighbourActivity_le h z)
    (by positivity)
    (by simpa only [show 3 * (2 * |z| * s) = 6 * |z| * s by ring]
      using hqhalf) N
  simpa only [show 3 * (2 * |z| * s) = 6 * |z| * s by ring] using htail

/-- Scaling every matrix activity by `z` makes an `r`-vertex connected
activity homogeneous of degree `r`. -/
theorem connectedActivity_matchingCellActivity_scale {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    connectedActivity matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E z) r =
      z ^ r * connectedActivity matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E 1) r := by
  classical
  unfold connectedActivity connectedActivityOnType
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [matchingCellActivity, one_mul]
  rw [Finset.prod_mul_distrib]
  simp
  ring

end LatinRectangles
