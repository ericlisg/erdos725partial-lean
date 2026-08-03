import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Coding finite labelled trees by root-parent functions

Fixing a root, the first edge on the unique path from a vertex to the root
determines its parent.  The resulting parent function determines the whole
tree.  Consequently the number of trees on a finite type `V` is at most
`|V|^|V|`.  This slightly loose version of Cayley's bound is sufficient for
the cluster estimate.
-/

namespace LatinRectangles

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable local instance edgeSetFintype (G : SimpleGraph V) :
    Fintype G.edgeSet := Fintype.ofFinite G.edgeSet

noncomputable local instance labelledTreePredicateDecidable :
    DecidablePred (fun T : SimpleGraph V ↦ T.IsTree) :=
  fun _ ↦ Classical.propDecidable _

/-- The unique path in a tree from `v` to the chosen root. -/
noncomputable def treePathToRoot {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) : T.Walk v root :=
  Classical.choose (hT.existsUnique_path v root)

omit [Fintype V] [DecidableEq V] in
theorem treePathToRoot_isPath {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) : (treePathToRoot hT root v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path v root)).1

omit [Fintype V] [DecidableEq V] in
theorem treePathToRoot_unique {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) (p : T.Walk v root) (hp : p.IsPath) :
    p = treePathToRoot hT root v :=
  (Classical.choose_spec (hT.existsUnique_path v root)).2 p hp

/-- The first vertex after `v` on the path from `v` to `root`; the root is
declared to be its own parent. -/
noncomputable def rootedTreeParent {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) : V :=
  if _hv : v = root then root
  else (treePathToRoot hT root v).snd

omit [Fintype V] in
theorem rootedTreeParent_eq_snd {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) (hv : v ≠ root) :
    rootedTreeParent hT root v = (treePathToRoot hT root v).snd := by
  simp [rootedTreeParent, hv]

omit [Fintype V] in
theorem rootedTreeParent_adj {T : SimpleGraph V} (hT : T.IsTree)
    (root v : V) (hv : v ≠ root) :
    T.Adj v (rootedTreeParent hT root v) := by
  rw [rootedTreeParent_eq_snd hT root v hv]
  exact (treePathToRoot hT root v).adj_snd
    (SimpleGraph.Walk.not_nil_of_ne hv)

/-- The set of all parent edges. -/
noncomputable def rootedTreeParentEdges {T : SimpleGraph V} (hT : T.IsTree)
    (root : V) : Finset (Sym2 V) :=
  ((Finset.univ : Finset V).erase root).image
    (fun v ↦ s(v, rootedTreeParent hT root v))

theorem rootedTreeParentEdgeMap_injective {T : SimpleGraph V}
    (hT : T.IsTree) (root : V) :
    Set.InjOn (fun v : V ↦ s(v, rootedTreeParent hT root v))
      ↑((Finset.univ : Finset V).erase root) := by
  intro a ha b hb hab
  have haroot : a ≠ root := by simpa using ha
  have hbroot : b ≠ root := by simpa using hb
  let pa := treePathToRoot hT root a
  let pb := treePathToRoot hT root b
  have hpa : pa.IsPath := treePathToRoot_isPath hT root a
  have hpb : pb.IsPath := treePathToRoot_isPath hT root b
  have hpaNonNil : ¬pa.Nil := SimpleGraph.Walk.not_nil_of_ne haroot
  have hpbNonNil : ¬pb.Nil := SimpleGraph.Walk.not_nil_of_ne hbroot
  have hab' : s(a, pa.snd) = s(b, pb.snd) := by
    simpa only [rootedTreeParent_eq_snd hT root a haroot,
      rootedTreeParent_eq_snd hT root b hbroot] using hab
  rw [Sym2.eq_iff] at hab'
  rcases hab' with hab' | hab'
  · exact hab'.1
  · have hsndA : pa.snd = b := hab'.2
    have hsndB : pb.snd = a := hab'.1.symm
    have htailA : pa.tail.IsPath := hpa.tail
    have htailB : pb.tail.IsPath := hpb.tail
    let qa : T.Walk b root := pa.tail.copy hsndA rfl
    let qb : T.Walk a root := pb.tail.copy hsndB rfl
    have hqa : qa.IsPath := by
      simpa only [qa, SimpleGraph.Walk.isPath_copy] using htailA
    have hqb : qb.IsPath := by
      simpa only [qb, SimpleGraph.Walk.isPath_copy] using htailB
    have hqaEq : qa = pb := treePathToRoot_unique hT root b qa hqa
    have hqbEq : qb = pa := treePathToRoot_unique hT root a qb hqb
    have hlenA : qa.length + 1 = pa.length := by
      simp only [qa, SimpleGraph.Walk.length_copy]
      exact SimpleGraph.Walk.length_tail_add_one hpaNonNil
    have hlenB : qb.length + 1 = pb.length := by
      simp only [qb, SimpleGraph.Walk.length_copy]
      exact SimpleGraph.Walk.length_tail_add_one hpbNonNil
    rw [hqaEq] at hlenA
    rw [hqbEq] at hlenB
    omega

theorem rootedTreeParentEdges_card {T : SimpleGraph V} (hT : T.IsTree)
    (root : V) :
    (rootedTreeParentEdges hT root).card + 1 = Fintype.card V := by
  classical
  rw [rootedTreeParentEdges, Finset.card_image_iff.mpr]
  · have hcardpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
    simp
    omega
  · intro a ha b hb hab
    exact rootedTreeParentEdgeMap_injective hT root ha hb hab

theorem rootedTreeParentEdges_subset_edgeFinset {T : SimpleGraph V}
    (hT : T.IsTree) (root : V) :
    rootedTreeParentEdges hT root ⊆ T.edgeFinset := by
  classical
  intro e he
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
  rw [SimpleGraph.mem_edgeFinset]
  exact rootedTreeParent_adj hT root v (by simpa using hv)

/-- The parent edges are exactly all edges of the tree. -/
theorem rootedTreeParentEdges_eq_edgeFinset {T : SimpleGraph V}
    (hT : T.IsTree) (root : V) :
    rootedTreeParentEdges hT root = T.edgeFinset := by
  classical
  apply Finset.eq_of_subset_of_card_le
    (rootedTreeParentEdges_subset_edgeFinset hT root)
  have hparent := rootedTreeParentEdges_card hT root
  have htree := hT.card_edgeFinset
  omega

/-- A tree bundled with its proof. -/
abbrev LabelledTree (V : Type*) := {T : SimpleGraph V // T.IsTree}

/-- The root-parent code of a labelled tree. -/
noncomputable def rootedTreeCode (root : V) : LabelledTree V → (V → V) :=
  fun T v ↦ rootedTreeParent T.2 root v

/-- Root-parent codes determine labelled trees injectively. -/
theorem rootedTreeCode_injective (root : V) :
    Function.Injective (rootedTreeCode root : LabelledTree V → (V → V)) := by
  classical
  intro T U hcode
  apply Subtype.ext
  apply SimpleGraph.ext
  funext a b
  apply propext
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet,
    ← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset,
    ← rootedTreeParentEdges_eq_edgeFinset T.2 root,
    ← rootedTreeParentEdges_eq_edgeFinset U.2 root]
  simp only [rootedTreeParentEdges, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨v, hv, ?_⟩
    rw [← he]
    have hvcode := congrFun hcode v
    change rootedTreeParent T.2 root v = rootedTreeParent U.2 root v at hvcode
    rw [hvcode]
  · rintro ⟨v, hv, he⟩
    refine ⟨v, hv, ?_⟩
    rw [← he]
    have hvcode := congrFun hcode v
    change rootedTreeParent T.2 root v = rootedTreeParent U.2 root v at hvcode
    rw [← hvcode]

/-- Crude Cayley bound obtained directly from the parent code. -/
theorem card_labelledTree_le_pow [Nonempty V] :
    Fintype.card (LabelledTree V) ≤
      Fintype.card V ^ Fintype.card V := by
  let root : V := Classical.choice (inferInstance : Nonempty V)
  have h := Fintype.card_le_of_injective (rootedTreeCode root)
    (rootedTreeCode_injective root)
  simpa only [Fintype.card_fun] using h

end LatinRectangles
