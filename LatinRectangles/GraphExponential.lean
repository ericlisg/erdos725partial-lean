import LatinRectangles.MomentCumulant
import LatinRectangles.BrokenCircuit
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# The finite connected-component exponential formula

This file supplies the exact finite combinatorics behind the hard-core
cluster expansion.  A graph is decomposed into its connected components,
with each component retained as a connected induced graph on the
corresponding block of the vertex partition.
-/

open scoped BigOperators

namespace LatinRectangles

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable local instance graphExponentialEdgeSetFintype
    {W : Type*} [Fintype W] (G : SimpleGraph W) : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

noncomputable local instance graphExponentialGraphDecidableEq
    {W : Type*} : DecidableEq (SimpleGraph W) :=
  Classical.decEq _

noncomputable local instance graphExponentialEdgeLinearOrder
    {W : Type*} [Fintype W] : LinearOrder (Sym2 W) := by
  let e : Sym2 W ≃ Fin (Fintype.card (Sym2 W)) := Fintype.equivFin _
  exact LinearOrder.lift' e e.injective

/-- The partition of a finite vertex type into connected components. -/
noncomputable def graphComponentPartition (G : SimpleGraph V) : TypePartition V := by
  classical
  exact Finpartition.ofSetoid G.reachableSetoid

theorem mem_graphComponentPartition_part_iff (G : SimpleGraph V) (x y : V) :
    y ∈ (graphComponentPartition G).part x ↔ G.Reachable x y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem graphComponentPartition_part_eq_iff (G : SimpleGraph V) (x y : V) :
    (graphComponentPartition G).part x =
        (graphComponentPartition G).part y ↔ G.Reachable x y := by
  classical
  constructor
  · intro h
    apply (mem_graphComponentPartition_part_iff G x y).mp
    exact ((graphComponentPartition G).mem_part_iff_part_eq_part
      (Finset.mem_univ y) (Finset.mem_univ x)).mpr h.symm
  · intro h
    have hmem := (mem_graphComponentPartition_part_iff G x y).mpr h
    exact ((graphComponentPartition G).mem_part_iff_part_eq_part
      (Finset.mem_univ y) (Finset.mem_univ x)).mp hmem |>.symm

/-- A part of the component partition, regarded as a set, is exactly the
support of the corresponding connected component. -/
theorem graphComponentPartition_part_eq_support (G : SimpleGraph V) (x : V) :
    ((graphComponentPartition G).part x : Set V) =
      (G.connectedComponentMk x).supp := by
  classical
  ext y
  change y ∈ (graphComponentPartition G).part x ↔ _
  rw [mem_graphComponentPartition_part_iff]
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact reachable_comm

/-- The graph induced on any part of the component partition is connected. -/
theorem connected_induce_graphComponentPartition_part (G : SimpleGraph V)
    (B : ↑(graphComponentPartition G).parts) :
    (G.induce (B.1 : Set V)).Connected := by
  classical
  obtain ⟨x, hx⟩ :=
    (graphComponentPartition G).nonempty_of_mem_parts B.2
  have hB : B.1 = (graphComponentPartition G).part x :=
    (graphComponentPartition G).part_eq_of_mem B.2 hx |>.symm
  let e : (B.1 : Set V) ≃ (G.connectedComponentMk x).supp :=
    Equiv.setCongr (by
      rw [hB]
      exact graphComponentPartition_part_eq_support G x)
  have hiso : G.induce (B.1 : Set V) ≃g
      (G.connectedComponentMk x).toSimpleGraph := {
    toEquiv := e
    map_rel_iff' := by
      intro u v
      change G.Adj u.1 v.1 ↔ G.Adj (e u).1 (e v).1
      have heu : (e u).1 = u.1 := rfl
      have hev : (e v).1 = v.1 := rfl
      rw [heu, hev] }
  exact (SimpleGraph.Iso.connected_iff hiso).mpr
    (G.connectedComponentMk x).connected_toSimpleGraph

/-- A connected graph carried by one block of a vertex partition. -/
abbrev ConnectedGraphOnPart (P : TypePartition V) (B : ↑P.parts) :=
  {G : SimpleGraph ↑(B.1 : Set V) // G.Connected}

/-- One connected graph on every block of a vertex partition. -/
abbrev ComponentGraphFamily (P : TypePartition V) :=
  (B : ↑P.parts) → ConnectedGraphOnPart P B

/-- Glue a family of connected block graphs without adding cross edges. -/
noncomputable def glueComponentGraphs (P : TypePartition V)
    (F : ComponentGraphFamily P) : SimpleGraph V :=
  ⨆ B : ↑P.parts, (F B).1.spanningCoe

theorem glueComponentGraphs_adj_iff (P : TypePartition V)
    (F : ComponentGraphFamily P) (x y : V) :
    (glueComponentGraphs P F).Adj x y ↔
      ∃ B : ↑P.parts, ∃ hx : x ∈ B.1, ∃ hy : y ∈ B.1,
        (F B).1.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  rw [glueComponentGraphs, SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨B, hB⟩
    rw [SimpleGraph.map_adj] at hB
    obtain ⟨u, v, huv, hux, hvy⟩ := hB
    subst x
    subst y
    exact ⟨B, u.2, v.2, huv⟩
  · rintro ⟨B, hx, hy, hxy⟩
    refine ⟨B, ?_⟩
    rw [SimpleGraph.map_adj]
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩

theorem part_eq_of_glueComponentGraphs_adj (P : TypePartition V)
    (F : ComponentGraphFamily P) {x y : V}
    (hxy : (glueComponentGraphs P F).Adj x y) :
    P.part x = P.part y := by
  obtain ⟨B, hx, hy, _⟩ :=
    (glueComponentGraphs_adj_iff P F x y).mp hxy
  exact (P.part_eq_of_mem B.2 hx).trans (P.part_eq_of_mem B.2 hy).symm

/-- Two vertices are reachable in the glued graph exactly when they lie in
the same partition block. -/
theorem glueComponentGraphs_reachable_iff (P : TypePartition V)
    (F : ComponentGraphFamily P) (x y : V) :
    (glueComponentGraphs P F).Reachable x y ↔ P.part x = P.part y := by
  classical
  constructor
  · intro hreach
    apply hreach.elim
    intro p
    induction p with
    | nil => rfl
    | @cons u v w huv p ih =>
        exact (part_eq_of_glueComponentGraphs_adj P F huv).trans
          (ih p.reachable)
  · intro hpart
    let B : ↑P.parts :=
      ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩
    have hx : x ∈ B.1 := P.mem_part (Finset.mem_univ x)
    have hy : y ∈ B.1 := by
      change y ∈ P.part x
      exact (P.mem_part_iff_part_eq_part
        (Finset.mem_univ y) (Finset.mem_univ x)).mpr hpart.symm
    have hsmall : (F B).1.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
      (F B).2.preconnected _ _
    have hspan : (F B).1.spanningCoe.Reachable x y :=
      hsmall.map (SimpleGraph.Embedding.spanningCoe (F B).1).toHom
    exact hspan.mono (le_iSup (fun C : ↑P.parts ↦ (F C).1.spanningCoe) B)

theorem graphComponentPartition_glueComponentGraphs
    (P : TypePartition V) (F : ComponentGraphFamily P) :
    graphComponentPartition (glueComponentGraphs P F) = P := by
  classical
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ :=
      (graphComponentPartition (glueComponentGraphs P F)).nonempty_of_mem_parts hB
    have hBeq : B =
        (graphComponentPartition (glueComponentGraphs P F)).part x :=
      (graphComponentPartition (glueComponentGraphs P F)).part_eq_of_mem hB hx |>.symm
    have hpart :
        (graphComponentPartition (glueComponentGraphs P F)).part x = P.part x := by
      ext y
      rw [mem_graphComponentPartition_part_iff,
        glueComponentGraphs_reachable_iff]
      constructor
      · intro h
        exact (P.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mpr h.symm
      · intro h
        exact (P.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mp h |>.symm
    rw [hBeq, hpart]
    exact P.part_mem.mpr (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hBeq : B = P.part x := (P.part_eq_of_mem hB hx).symm
    have hpart :
        (graphComponentPartition (glueComponentGraphs P F)).part x = P.part x := by
      ext y
      rw [mem_graphComponentPartition_part_iff,
        glueComponentGraphs_reachable_iff]
      constructor
      · intro h
        exact (P.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mpr h.symm
      · intro h
        exact (P.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mp h |>.symm
    rw [hBeq, ← hpart]
    exact (graphComponentPartition (glueComponentGraphs P F)).part_mem.mpr
      (Finset.mem_univ x)

/-- Restricting a glued graph to one block recovers that block graph. -/
theorem induce_glueComponentGraphs_part (P : TypePartition V)
    (F : ComponentGraphFamily P) (B : ↑P.parts) :
    (glueComponentGraphs P F).induce (B.1 : Set V) = (F B).1 := by
  classical
  apply SimpleGraph.ext
  funext x y
  apply propext
  change (glueComponentGraphs P F).Adj x.1 y.1 ↔ (F B).1.Adj x y
  rw [glueComponentGraphs_adj_iff]
  constructor
  · rintro ⟨C, hx, hy, hxy⟩
    have hCB : C.1 = B.1 := P.eq_of_mem_parts C.2 B.2 hx x.2
    have hC : C = B := Subtype.ext hCB
    subst C
    simpa only [Subtype.coe_eta] using hxy
  · intro hxy
    exact ⟨B, x.2, y.2, hxy⟩

/-- The connected induced graphs of a graph, indexed by its component
partition. -/
noncomputable def graphComponentFamily (G : SimpleGraph V) :
    ComponentGraphFamily (graphComponentPartition G) :=
  fun B ↦ ⟨G.induce (B.1 : Set V),
    connected_induce_graphComponentPartition_part G B⟩

theorem glue_graphComponentFamily (G : SimpleGraph V) :
    glueComponentGraphs (graphComponentPartition G)
      (graphComponentFamily G) = G := by
  classical
  apply SimpleGraph.ext
  funext x y
  apply propext
  rw [glueComponentGraphs_adj_iff]
  constructor
  · rintro ⟨B, hx, hy, hxy⟩
    exact hxy
  · intro hxy
    let B : ↑(graphComponentPartition G).parts :=
      ⟨(graphComponentPartition G).part x,
        (graphComponentPartition G).part_mem.mpr (Finset.mem_univ x)⟩
    have hxB : x ∈ B.1 :=
      (graphComponentPartition G).mem_part (Finset.mem_univ x)
    have hyB : y ∈ B.1 :=
      (mem_graphComponentPartition_part_iff G x y).mpr hxy.reachable
    exact ⟨B, hxB, hyB, hxy⟩

/-- The total type of a vertex partition equipped with a connected graph on
each block. -/
abbrev GraphComponentData (V : Type*) [Fintype V] [DecidableEq V] :=
  Σ P : TypePartition V, ComponentGraphFamily P

/-- Glue all component data into one graph. -/
noncomputable def glueGraphComponentData (d : GraphComponentData V) :
    SimpleGraph V :=
  glueComponentGraphs d.1 d.2

/-- Exact finite equivalence between graphs and their connected-component
data. -/
noncomputable def graphComponentDataEquiv :
    GraphComponentData V ≃ SimpleGraph V := by
  classical
  apply Equiv.ofBijective glueGraphComponentData
  constructor
  · rintro ⟨P, F⟩ ⟨Q, K⟩ hglue
    change glueComponentGraphs P F = glueComponentGraphs Q K at hglue
    have hPQ : P = Q := by
      rw [← graphComponentPartition_glueComponentGraphs P F,
        ← graphComponentPartition_glueComponentGraphs Q K, hglue]
    subst Q
    change glueComponentGraphs P F = glueComponentGraphs P K at hglue
    have hFK : F = K := by
      funext B
      apply Subtype.ext
      rw [← induce_glueComponentGraphs_part P F B,
        ← induce_glueComponentGraphs_part P K B, hglue]
    subst K
    rfl
  · intro G
    refine ⟨⟨graphComponentPartition G, graphComponentFamily G⟩, ?_⟩
    exact glue_graphComponentFamily G

theorem pairwiseDisjoint_componentGraph_edgeFinset (P : TypePartition V)
    (F : ComponentGraphFamily P) :
    ((Finset.univ : Finset ↑P.parts) : Set ↑P.parts).PairwiseDisjoint
      (fun B ↦ (F B).1.spanningCoe.edgeFinset) := by
  classical
  intro B hB C hC hBC
  change Disjoint (F B).1.spanningCoe.edgeFinset
    (F C).1.spanningCoe.edgeFinset
  rw [SimpleGraph.disjoint_edgeFinset, SimpleGraph.disjoint_left]
  intro x y hxyB hxyC
  have hxB : x ∈ B.1 :=
    SimpleGraph.Subgraph.mem_of_adj_spanningCoe (F B).1 hxyB
  have hxC : x ∈ C.1 :=
    SimpleGraph.Subgraph.mem_of_adj_spanningCoe (F C).1 hxyC
  have hparts : B.1 = C.1 := P.eq_of_mem_parts B.2 C.2 hxB hxC
  exact hBC (Subtype.ext hparts)

theorem edgeFinset_glueComponentGraphs (P : TypePartition V)
    (F : ComponentGraphFamily P) :
    (glueComponentGraphs P F).edgeFinset =
      (Finset.univ : Finset ↑P.parts).biUnion
        (fun B ↦ (F B).1.spanningCoe.edgeFinset) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (⨆ B : ↑P.parts, (F B).1.spanningCoe).Adj x y ↔
        ∃ B : ↑P.parts, (F B).1.spanningCoe.Adj x y
      exact SimpleGraph.iSup_adj

theorem card_edgeFinset_glueComponentGraphs (P : TypePartition V)
    (F : ComponentGraphFamily P) :
    (glueComponentGraphs P F).edgeFinset.card =
      ∑ B : ↑P.parts, (F B).1.edgeFinset.card := by
  classical
  rw [edgeFinset_glueComponentGraphs,
    Finset.card_biUnion (pairwiseDisjoint_componentGraph_edgeFinset P F)]
  apply Finset.sum_congr rfl
  intro B hB
  let e := Function.Embedding.subtype (B.1 : Set V)
  have hmap : (F B).1.spanningCoe.edgeFinset =
      (F B).1.edgeFinset.map e.sym2Map := by
    ext q
    induction q using Sym2.ind with
    | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_map]
        constructor
        · intro hxy
          rw [SimpleGraph.map_adj] at hxy
          obtain ⟨u, v, huv, hux, hvy⟩ := hxy
          subst x
          subst y
          exact ⟨s(u, v), huv, rfl⟩
        · rintro ⟨q, hq, hqeq⟩
          induction q using Sym2.ind with
          | _ u v =>
              rw [SimpleGraph.mem_edgeSet] at hq
              change s(e u, e v) = s(x, y) at hqeq
              rw [Sym2.eq_iff] at hqeq
              rcases hqeq with h | h
              · rcases h with ⟨hux, hvy⟩
                rw [← hux, ← hvy]
                exact (SimpleGraph.Embedding.spanningCoe (F B).1).toHom.map_adj hq
              · rcases h with ⟨huy, hvx⟩
                rw [← hvx, ← huy]
                exact (SimpleGraph.Embedding.spanningCoe (F B).1).toHom.map_adj hq.symm
  rw [hmap, Finset.card_map]

theorem graphSign_glueComponentGraphs (P : TypePartition V)
    (F : ComponentGraphFamily P) :
    (-1 : ℤ) ^ (glueComponentGraphs P F).edgeFinset.card =
      ∏ B : ↑P.parts, (-1 : ℤ) ^ (F B).1.edgeFinset.card := by
  rw [card_edgeFinset_glueComponentGraphs]
  exact (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset ↑P.parts)
    (fun B ↦ (F B).1.edgeFinset.card) (-1 : ℤ)).symm

theorem glueComponentGraphs_le_iff (P : TypePartition V)
    (F : ComponentGraphFamily P) (H : SimpleGraph V) :
    glueComponentGraphs P F ≤ H ↔
      ∀ B : ↑P.parts, (F B).1 ≤ H.induce (B.1 : Set V) := by
  constructor
  · intro h B
    rw [← induce_glueComponentGraphs_part P F B]
    exact fun _ _ hxy ↦ h hxy
  · intro h
    rw [glueComponentGraphs]
    refine iSup_le fun B ↦ ?_
    exact le_trans (SimpleGraph.map_monotone
      (Function.Embedding.subtype (B.1 : Set V)) (h B))
      (SimpleGraph.spanningCoe_induce_le H (B.1 : Set V))

/-- Spanning subgraphs of a fixed finite graph. -/
abbrev SubgraphOf (H : SimpleGraph V) := {G : SimpleGraph V // G ≤ H}

/-- A spanning subgraph is equivalently a subset of the ambient edge
finset. -/
noncomputable def subgraphEdgeFinsetEquiv (H : SimpleGraph V) :
    SubgraphOf H ≃ {s : Finset (Sym2 V) // s ⊆ H.edgeFinset} where
  toFun G := ⟨G.1.edgeFinset,
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr G.2⟩
  invFun s := ⟨SimpleGraph.fromEdgeSet (s.1 : Set (Sym2 V)), by
    rw [← SimpleGraph.edgeFinset_subset_edgeFinset]
    intro e he
    rw [SimpleGraph.mem_edgeFinset,
      SimpleGraph.edgeSet_fromEdgeSet] at he
    exact s.2 (by simpa using he.1)⟩
  left_inv G := by
    apply Subtype.ext
    change SimpleGraph.fromEdgeSet (G.1.edgeFinset : Set (Sym2 V)) = G.1
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv s := by
    apply Subtype.ext
    ext e
    simp only [SimpleGraph.mem_edgeFinset,
      SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe]
    constructor
    · exact And.left
    · intro he
      exact ⟨he, by
        simpa only [Sym2.mem_diagSet_iff_isDiag] using
          H.not_isDiag_of_mem_edgeFinset (s.2 he)⟩

/-- Alternating sum over all spanning subgraphs. -/
noncomputable def subgraphAlternatingSum (H : SimpleGraph V) : ℤ :=
  by
    classical
    exact ∑ G : SubgraphOf H, (-1 : ℤ) ^ G.1.edgeFinset.card

def subsetPowersetEquiv (H : SimpleGraph V) :
    {s : Finset (Sym2 V) // s ⊆ H.edgeFinset} ≃
      ↑H.edgeFinset.powerset where
  toFun s := ⟨s.1, Finset.mem_powerset.mpr s.2⟩
  invFun s := ⟨s.1, Finset.mem_powerset.mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem subgraphAlternatingSum_eq_powerset (H : SimpleGraph V) :
    subgraphAlternatingSum H =
      ∑ s ∈ H.edgeFinset.powerset, (-1 : ℤ) ^ s.card := by
  classical
  unfold subgraphAlternatingSum
  calc
    (∑ G : SubgraphOf H, (-1 : ℤ) ^ G.1.edgeFinset.card) =
        ∑ s : {s : Finset (Sym2 V) // s ⊆ H.edgeFinset},
          (-1 : ℤ) ^ s.1.card := by
      apply Fintype.sum_equiv (subgraphEdgeFinsetEquiv H)
      intro G
      rfl
    _ = ∑ s : ↑H.edgeFinset.powerset,
          (-1 : ℤ) ^ s.1.card := by
      apply Fintype.sum_equiv (subsetPowersetEquiv H)
      intro s
      rfl
    _ = ∑ s ∈ H.edgeFinset.powerset, (-1 : ℤ) ^ s.card := by
      simpa using (Finset.sum_attach H.edgeFinset.powerset
        (fun s ↦ (-1 : ℤ) ^ s.card))

theorem subgraphAlternatingSum_eq_ite (H : SimpleGraph V) :
    subgraphAlternatingSum H = if H = ⊥ then 1 else 0 := by
  classical
  rw [subgraphAlternatingSum_eq_powerset,
    Finset.sum_powerset_neg_one_pow_card]
  by_cases hH : H = ⊥
  · subst H
    simp
  · have hedge : H.edgeFinset ≠ ∅ := by
      intro he
      exact hH (SimpleGraph.edgeFinset_eq_empty.mp he)
    simp [hH, hedge]

/-- Connected spanning subgraphs of `H`, as a subtype rather than a
filtered finset. -/
abbrev ConnectedSubgraphOf (H : SimpleGraph V) :=
  {K : {G : SimpleGraph V // G.Connected} // K.1 ≤ H}

noncomputable local instance connectedSubgraphOfFintype
    (H : SimpleGraph V) : Fintype (ConnectedSubgraphOf H) :=
  Fintype.ofFinite _

noncomputable def connectedSubgraphFamilyEquiv (H : SimpleGraph V) :
    ConnectedSubgraphOf H ≃ ↑(connectedGraphFamily H) := by
  classical
  exact {
    toFun := fun K ↦ ⟨K.1.1,
      (mem_connectedGraphFamily_iff H K.1.1).mpr ⟨K.1.2, K.2⟩⟩
    invFun := fun K ↦ ⟨⟨K.1,
      (mem_connectedGraphFamily_iff H K.1).mp K.2 |>.1⟩,
        (mem_connectedGraphFamily_iff H K.1).mp K.2 |>.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

set_option maxHeartbeats 500000 in
theorem sum_connectedSubgraphOf_eq_ursell (H : SimpleGraph V) :
    (∑ K : ConnectedSubgraphOf H,
      (-1 : ℤ) ^ K.1.1.edgeFinset.card) = ursellCoefficient H := by
  classical
  calc
    (∑ K : ConnectedSubgraphOf H,
        (-1 : ℤ) ^ K.1.1.edgeFinset.card) =
        ∑ G : ↑(connectedGraphFamily H),
          (-1 : ℤ) ^ G.1.edgeFinset.card := by
      apply Fintype.sum_equiv (connectedSubgraphFamilyEquiv H)
      intro K
      rfl
    _ = ∑ G ∈ connectedGraphFamily H,
          (-1 : ℤ) ^ G.edgeFinset.card := by
      simpa using (Finset.sum_attach (connectedGraphFamily H)
        (fun G ↦ (-1 : ℤ) ^ G.edgeFinset.card))
    _ = ursellCoefficient H :=
      (ursellCoefficient_eq_connectedGraphSum H).symm

/-- A connected subgraph of the induced ambient graph on every block. -/
abbrev RestrictedComponentFamily (P : TypePartition V)
    (H : SimpleGraph V) :=
  (B : ↑P.parts) → ConnectedSubgraphOf (H.induce (B.1 : Set V))

/-- Regroup the blockwise subgraph conditions as a dependent product. -/
noncomputable def restrictedComponentDataEquiv (H : SimpleGraph V) :
    {d : GraphComponentData V // glueGraphComponentData d ≤ H} ≃
      Σ P : TypePartition V, RestrictedComponentFamily P H where
  toFun d := ⟨d.1.1, fun B ↦ ⟨d.1.2 B,
    (glueComponentGraphs_le_iff d.1.1 d.1.2 H).mp d.2 B⟩⟩
  invFun d := ⟨⟨d.1, fun B ↦ (d.2 B).1⟩,
    (glueComponentGraphs_le_iff d.1 (fun B ↦ (d.2 B).1) H).mpr
      (fun B ↦ (d.2 B).2)⟩
  left_inv d := by
    apply Subtype.ext
    apply Sigma.ext rfl
    rfl
  right_inv d := by
    apply Sigma.ext rfl
    rfl

/-- Component data satisfying the blockwise ambient restrictions glues
exactly to a spanning subgraph of `H`. -/
noncomputable def restrictedComponentFamilyEquivSubgraph
    (H : SimpleGraph V) :
    (Σ P : TypePartition V, RestrictedComponentFamily P H) ≃
      SubgraphOf H :=
  (restrictedComponentDataEquiv H).symm.trans
    ((graphComponentDataEquiv (V := V)).subtypeEquiv fun _ ↦ Iff.rfl)

set_option maxHeartbeats 800000 in
/-- The exact finite exponential formula for alternating subgraph sums. -/
theorem subgraphAlternatingSum_eq_partition_product (H : SimpleGraph V) :
    subgraphAlternatingSum H =
      ∑ P : TypePartition V,
        ∏ B : ↑P.parts, ursellCoefficient (H.induce (B.1 : Set V)) := by
  classical
  calc
    subgraphAlternatingSum H =
        ∑ d : (Σ P : TypePartition V, RestrictedComponentFamily P H),
          ∏ B : ↑d.1.parts,
            (-1 : ℤ) ^ (d.2 B).1.1.edgeFinset.card := by
      unfold subgraphAlternatingSum
      symm
      apply Fintype.sum_equiv (restrictedComponentFamilyEquivSubgraph H)
      intro d
      simpa only [restrictedComponentFamilyEquivSubgraph,
        Equiv.trans_apply, Equiv.subtypeEquiv_apply,
        restrictedComponentDataEquiv, glueGraphComponentData] using
        (graphSign_glueComponentGraphs d.1 (fun B ↦ (d.2 B).1)).symm
    _ = ∑ P : TypePartition V,
        ∑ F : RestrictedComponentFamily P H,
          ∏ B : ↑P.parts,
            (-1 : ℤ) ^ (F B).1.1.edgeFinset.card := by
      rw [Fintype.sum_sigma]
    _ = ∑ P : TypePartition V,
        ∏ B : ↑P.parts,
          ∑ K : ConnectedSubgraphOf (H.induce (B.1 : Set V)),
            (-1 : ℤ) ^ K.1.1.edgeFinset.card := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [Fintype.prod_sum]
    _ = ∑ P : TypePartition V,
        ∏ B : ↑P.parts, ursellCoefficient (H.induce (B.1 : Set V)) := by
      apply Finset.sum_congr rfl
      intro P hP
      apply Finset.prod_congr rfl
      intro B hB
      exact sum_connectedSubgraphOf_eq_ursell (H.induce (B.1 : Set V))

/-! ## Relabelling invariance -/

omit [Fintype V] [DecidableEq V] in
theorem simpleGraph_apply_eq_map {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) :
    e.simpleGraph G = G.map e.toEmbedding := by
  rw [Equiv.simpleGraph_apply]
  exact (SimpleGraph.map_symm G e.symm).symm

omit [Fintype V] [DecidableEq V] in
theorem simpleGraph_connected_iff {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) :
    (e.simpleGraph G).Connected ↔ G.Connected := by
  rw [simpleGraph_apply_eq_map]
  exact (SimpleGraph.Iso.connected_iff (SimpleGraph.Iso.map e G)).symm

omit [Fintype V] [DecidableEq V] in
theorem simpleGraph_le_iff {W : Type*} [Fintype W] [DecidableEq W]
    (e : V ≃ W) (G H : SimpleGraph V) :
    e.simpleGraph G ≤ e.simpleGraph H ↔ G ≤ H := by
  rw [Equiv.simpleGraph_apply, Equiv.simpleGraph_apply]
  constructor
  · intro h
    have h' := SimpleGraph.comap_monotone e.toEmbedding h
    simpa using h'
  · intro h
    exact SimpleGraph.comap_monotone e.symm.toEmbedding h

omit [DecidableEq V] in
theorem card_edgeFinset_simpleGraph {W : Type*} [Fintype W]
    [DecidableEq W] (e : V ≃ W) (G : SimpleGraph V) :
    (e.simpleGraph G).edgeFinset.card = G.edgeFinset.card := by
  rw [simpleGraph_apply_eq_map]
  exact (SimpleGraph.Iso.card_edgeFinset_eq
    (SimpleGraph.Iso.map e G)).symm

set_option maxHeartbeats 500000 in
theorem ursellCoefficient_simpleGraph {W : Type*} [Fintype W]
    [DecidableEq W] (e : V ≃ W) (H : SimpleGraph V) :
    ursellCoefficient (e.simpleGraph H) = ursellCoefficient H := by
  classical
  unfold ursellCoefficient
  symm
  apply Fintype.sum_equiv e.simpleGraph
  intro G
  rw [simpleGraph_connected_iff e G,
    simpleGraph_le_iff e G H, card_edgeFinset_simpleGraph e G]

end LatinRectangles
