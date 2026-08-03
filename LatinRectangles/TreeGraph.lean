import LatinRectangles.OrderedTreeActivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The tree-graph reduction

This file separates the finite alternating connected-graph coefficient from
its analytic summation.  The final theorem proves the complete analytic
tree-graph reduction from the pointwise Penrose inequality: every fixed tree
is summed by `fixedConnectedGraphActivity_le`, and the number of labelled
trees is bounded by the root-parent code from `RootedTreeCode`.
-/

open scoped BigOperators

namespace LatinRectangles

noncomputable local instance graphEdgeSetFintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

noncomputable local instance treeGraphLabelledTreePredicateDecidable {V : Type*}
    [Fintype V] [DecidableEq V] :
    DecidablePred (fun T : SimpleGraph V ↦ T.IsTree) :=
  fun _ ↦ Classical.propDecidable _

/-- Alternating sum over the connected spanning subgraphs of `H`. -/
noncomputable def ursellCoefficient {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) : ℤ := by
  classical
  exact ∑ G : SimpleGraph V,
    if G.Connected ∧ G ≤ H then (-1 : ℤ) ^ G.edgeFinset.card else 0

/-- Number of labelled spanning trees contained in `H`, represented as a
real sum so that it can be used directly in activity estimates. -/
noncomputable def spanningTreeIndicatorSum {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) : ℝ := by
  classical
  exact ∑ T : LabelledTree V, if T.1 ≤ H then 1 else 0

/-- The finite Penrose inequality, isolated as a proposition while its
combinatorial proof is developed below. -/
def HasPointwiseTreeGraphBound (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ H : SimpleGraph V,
    |((ursellCoefficient H : ℤ) : ℝ)| ≤ spanningTreeIndicatorSum H

/-- Assuming the finite pointwise tree-graph inequality, its weighted tuple
sum is bounded by one fixed-tree estimate for each labelled tree. -/
theorem ursellActivitySum_le_tree_count {α : Type*} [Fintype α]
    {r : ℕ} (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r)
    (hPenrose : HasPointwiseTreeGraphBound (Fin r)) :
    (∑ x : Fin r → α,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, a (x i)) ≤
      (Fintype.card (LabelledTree (Fin r)) : ℝ) *
        (W * Δ ^ (r - 1)) := by
  classical
  have hprod0 : ∀ x : Fin r → α, 0 ≤ ∏ i, a (x i) := by
    intro x
    exact Finset.prod_nonneg fun i hi ↦ ha _
  calc
    (∑ x : Fin r → α,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, a (x i)) ≤
        ∑ x : Fin r → α,
          spanningTreeIndicatorSum (tupleRelationGraph R hR x) *
            ∏ i, a (x i) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (hPenrose (tupleRelationGraph R hR x)) (hprod0 x)
    _ = ∑ T : LabelledTree (Fin r),
        ∑ x : Fin r → α, compatibleTupleActivity R hR a T.1 x := by
      simp only [spanningTreeIndicatorSum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hcompat : T.1 ≤ tupleRelationGraph R hR x
      · simp [compatibleTupleActivity, hcompat]
      · simp [compatibleTupleActivity, hcompat]
    _ ≤ ∑ _T : LabelledTree (Fin r), W * Δ ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro T hT
      exact fixedConnectedGraphActivity_le R hR a T.1 T.2.isConnected
        ha hW hΔ hΔ0 hr
    _ = (Fintype.card (LabelledTree (Fin r)) : ℝ) *
        (W * Δ ^ (r - 1)) := by
      simp

/-- The root-parent encoding turns the preceding bound into the explicit
constant-exponential estimate `r^r W Δ^(r-1)`. -/
theorem ursellActivitySum_le_pow {α : Type*} [Fintype α]
    {r : ℕ} (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r)
    (hPenrose : HasPointwiseTreeGraphBound (Fin r)) :
    (∑ x : Fin r → α,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, a (x i)) ≤
      (r : ℝ) ^ r * (W * Δ ^ (r - 1)) := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hbase : 0 ≤ W * Δ ^ (r - 1) := by
    apply mul_nonneg
    · exact (Finset.sum_nonneg fun x hx ↦ ha x).trans hW
    · positivity
  calc
    (∑ x : Fin r → α,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, a (x i)) ≤
        (Fintype.card (LabelledTree (Fin r)) : ℝ) *
          (W * Δ ^ (r - 1)) :=
      ursellActivitySum_le_tree_count R hR a ha hW hΔ hΔ0 hr hPenrose
    _ ≤ (r : ℝ) ^ r * (W * Δ ^ (r - 1)) := by
      apply mul_le_mul_of_nonneg_right _ hbase
      have hc : Fintype.card (LabelledTree (Fin r)) ≤ r ^ r := by
        simpa using (card_labelledTree_le_pow (V := Fin r))
      exact_mod_cast hc

end LatinRectangles
