import LatinRectangles.TreeGraph
import LatinRectangles.IntervalPartition

/-!
# Graph interval partitions imply the Penrose bound

Connected spanning subgraphs and spanning trees are represented by their
edge finsets.  Any Boolean-interval partition of the former indexed by the
latter immediately supplies the pointwise tree-graph inequality.
-/

open scoped BigOperators

namespace LatinRectangles

noncomputable local instance graphIntervalEdgeSetFintype {V : Type*}
    [Fintype V] (G : SimpleGraph V) : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

noncomputable local instance graphIntervalTreePredicateDecidable {V : Type*}
    [Fintype V] [DecidableEq V] :
    DecidablePred (fun T : SimpleGraph V ↦ T.IsTree) :=
  fun _ ↦ Classical.propDecidable _

/-- Edge sets of connected spanning subgraphs of `H`. -/
noncomputable def connectedGraphEdgeFamily {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact ((Finset.univ.filter fun G : SimpleGraph V ↦
    G.Connected ∧ G ≤ H).image fun G ↦ G.edgeFinset)

/-- Edge sets of labelled spanning trees contained in `H`. -/
noncomputable def spanningTreeEdgeFamily {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact ((Finset.univ.filter fun T : LabelledTree V ↦ T.1 ≤ H).image
    fun T ↦ T.1.edgeFinset)

theorem ursellCoefficient_eq_edgeFamilySum {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) :
    ursellCoefficient H =
      ∑ s ∈ connectedGraphEdgeFamily H, (-1 : ℤ) ^ s.card := by
  classical
  rw [ursellCoefficient, connectedGraphEdgeFamily]
  calc
    (∑ G : SimpleGraph V,
        if G.Connected ∧ G ≤ H then (-1 : ℤ) ^ G.edgeFinset.card else 0) =
        ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph V ↦
          G.Connected ∧ G ≤ H), (-1 : ℤ) ^ G.edgeFinset.card := by
      rw [Finset.sum_ite]
      simp
    _ = ∑ s ∈
        (Finset.univ.filter fun G : SimpleGraph V ↦ G.Connected ∧ G ≤ H).image
          (fun G ↦ G.edgeFinset), (-1 : ℤ) ^ s.card := by
      symm
      apply Finset.sum_image
      intro G hG K hK hGK
      exact SimpleGraph.edgeFinset_inj.mp hGK

theorem spanningTreeIndicatorSum_eq_card_edgeFamily
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    spanningTreeIndicatorSum H = (spanningTreeEdgeFamily H).card := by
  classical
  rw [spanningTreeIndicatorSum, spanningTreeEdgeFamily]
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro T hT U hU hTU
    apply Subtype.ext
    exact SimpleGraph.edgeFinset_inj.mp hTU

/-- A Penrose interval partition of the connected edge sets of `H`. -/
abbrev GraphEdgeIntervalPartition {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) :=
  FinsetIntervalPartition (connectedGraphEdgeFamily H)
    (spanningTreeEdgeFamily H)

/-- A graph interval partition yields the finite pointwise tree-graph
inequality. -/
theorem hasPointwiseTreeGraphBound_of_intervalPartitions
    (V : Type*) [Fintype V] [DecidableEq V]
    (hpartition : ∀ H : SimpleGraph V,
      Nonempty (GraphEdgeIntervalPartition H)) :
    HasPointwiseTreeGraphBound V := by
  intro H
  let P : GraphEdgeIntervalPartition H := Classical.choice (hpartition H)
  have hP := P.abs_alternating_sum_le_card
  rw [ursellCoefficient_eq_edgeFamilySum,
    spanningTreeIndicatorSum_eq_card_edgeFamily]
  exact_mod_cast hP

end LatinRectangles
