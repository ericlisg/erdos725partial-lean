import LatinRectangles.GraphIntervalPartition
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Broken-circuit edge toggling

Fix a total order on the ambient edges.  An edge is eligible when it closes a
cycle using only smaller edges.  Toggling the least eligible edge is the
Whitney broken-circuit sign-reversing involution.
-/

namespace LatinRectangles

open SimpleGraph
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]
  [LinearOrder (Sym2 V)]

noncomputable local instance brokenCircuitEdgeSetFintype
    (G : SimpleGraph V) : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

/-- The part of `G` consisting of edges strictly below `e`. -/
noncomputable def lowerEdgeGraph (G : SimpleGraph V) (e : Sym2 V) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    ↑(G.edgeFinset.filter fun f ↦ f < e)

/-- The one-edge graph carried by `e`. -/
def singletonEdgeGraph (e : Sym2 V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e}

/-- `e` closes a cycle made from smaller edges of `G`.  Membership in the
ambient graph `H` ensures that adding `e` stays inside `H`. -/
def brokenCircuitEligible (H G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧ ∃ v : V,
    ∃ c : (lowerEdgeGraph G e ⊔ singletonEdgeGraph e).Walk v v,
      c.IsCycle ∧ e ∈ c.edges

/-- All eligible ambient edges. -/
noncomputable def brokenCircuitEdges (H G : SimpleGraph V) :
    Finset (Sym2 V) := by
  classical
  exact H.edgeFinset.filter (brokenCircuitEligible H G)

/-- Toggle one edge in a graph. -/
noncomputable def toggleEdgeGraph (G : SimpleGraph V) (e : Sym2 V) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet ↑(G.edgeFinset ∆ {e})

omit [DecidableEq V] in
theorem lowerEdgeGraph_edgeFinset (G : SimpleGraph V) (e : Sym2 V) :
    (lowerEdgeGraph G e).edgeFinset =
      G.edgeFinset.filter fun f ↦ f < e := by
  classical
  ext f
  simp only [lowerEdgeGraph, SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff,
    Sym2.mem_diagSet_iff_isDiag, Finset.mem_coe, Finset.mem_filter]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    exact G.not_isDiag_of_mem_edgeSet h.1

omit [LinearOrder (Sym2 V)] in
theorem toggleEdgeGraph_edgeFinset (G : SimpleGraph V) (e : Sym2 V)
    (he : ¬e.IsDiag) :
    (toggleEdgeGraph G e).edgeFinset = G.edgeFinset ∆ {e} := by
  classical
  ext f
  simp only [toggleEdgeGraph, SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe,
    Finset.mem_symmDiff, Finset.mem_singleton,
    Sym2.mem_diagSet_iff_isDiag]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with h | h
    · exact G.not_isDiag_of_mem_edgeSet h.1
    · simpa [h.1] using he

omit [LinearOrder (Sym2 V)] in
@[simp] theorem toggleEdgeGraph_toggleEdgeGraph (G : SimpleGraph V)
    (e : Sym2 V) (he : ¬e.IsDiag) :
    toggleEdgeGraph (toggleEdgeGraph G e) e = G := by
  classical
  apply SimpleGraph.edgeFinset_inj.mp
  rw [toggleEdgeGraph_edgeFinset _ e he,
    toggleEdgeGraph_edgeFinset G e he]
  simp only [symmDiff_symmDiff_cancel_right]

omit [LinearOrder (Sym2 V)] in
theorem mem_toggleEdgeGraph_edgeFinset_iff (G : SimpleGraph V)
    (e f : Sym2 V) (he : ¬e.IsDiag) :
    f ∈ (toggleEdgeGraph G e).edgeFinset ↔
      (f ∈ G.edgeFinset ∧ f ≠ e) ∨ (f = e ∧ e ∉ G.edgeFinset) := by
  rw [toggleEdgeGraph_edgeFinset G e he, Finset.mem_symmDiff]
  simp only [Finset.mem_singleton]
  aesop

/-- Toggling `e` does not change edges below any `f ≤ e`. -/
theorem lowerEdgeGraph_toggle_eq (G : SimpleGraph V) (e f : Sym2 V)
    (he : ¬e.IsDiag) (hfe : f ≤ e) :
    lowerEdgeGraph (toggleEdgeGraph G e) f = lowerEdgeGraph G f := by
  classical
  apply SimpleGraph.edgeFinset_inj.mp
  rw [lowerEdgeGraph_edgeFinset, lowerEdgeGraph_edgeFinset]
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxf⟩
    have hxe : x ≠ e := by
      intro h
      subst x
      exact (not_lt_of_ge hfe) hxf
    have hx' := (mem_toggleEdgeGraph_edgeFinset_iff G e x he).mp hx
    exact ⟨(hx'.resolve_right fun h ↦ hxe h.1).1, hxf⟩
  · rintro ⟨hx, hxf⟩
    have hxe : x ≠ e := by
      intro h
      subst x
      exact (not_lt_of_ge hfe) hxf
    refine ⟨(mem_toggleEdgeGraph_edgeFinset_iff G e x he).mpr ?_, hxf⟩
    exact Or.inl ⟨hx, hxe⟩

/-- Eligibility of `f` is unaffected by toggling a weakly larger edge. -/
theorem brokenCircuitEligible_toggle_iff (H G : SimpleGraph V)
    (e f : Sym2 V) (he : ¬e.IsDiag) (hfe : f ≤ e) :
    brokenCircuitEligible H (toggleEdgeGraph G e) f ↔
      brokenCircuitEligible H G f := by
  unfold brokenCircuitEligible
  rw [lowerEdgeGraph_toggle_eq G e f he hfe]

/-- The least eligible edge, defined when the eligible set is nonempty. -/
noncomputable def leastBrokenCircuitEdge (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) : Sym2 V :=
  (brokenCircuitEdges H G).min' h

omit [DecidableEq V] in
theorem leastBrokenCircuitEdge_mem (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    leastBrokenCircuitEdge H G h ∈ brokenCircuitEdges H G :=
  Finset.min'_mem _ _

omit [DecidableEq V] in
theorem leastBrokenCircuitEdge_eligible (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    brokenCircuitEligible H G (leastBrokenCircuitEdge H G h) := by
  classical
  exact Finset.mem_filter.mp (leastBrokenCircuitEdge_mem H G h) |>.2

omit [DecidableEq V] in
theorem leastBrokenCircuitEdge_not_isDiag (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    ¬(leastBrokenCircuitEdge H G h).IsDiag := by
  classical
  have hm := Finset.mem_filter.mp (leastBrokenCircuitEdge_mem H G h) |>.1
  exact H.not_isDiag_of_mem_edgeFinset hm

omit [DecidableEq V] in
theorem mem_brokenCircuitEdges_iff (H G : SimpleGraph V) (e : Sym2 V) :
    e ∈ brokenCircuitEdges H G ↔ brokenCircuitEligible H G e := by
  classical
  rw [brokenCircuitEdges, Finset.mem_filter]
  constructor
  · exact And.right
  · intro he
    exact ⟨by
      rw [SimpleGraph.mem_edgeFinset]
      exact he.1, he⟩

/-- The least eligible edge remains least after it is toggled. -/
theorem leastBrokenCircuitEdge_toggle_eq (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    let e := leastBrokenCircuitEdge H G h
    let he := leastBrokenCircuitEdge_not_isDiag H G h
    let h' : (brokenCircuitEdges H (toggleEdgeGraph G e)).Nonempty := by
      refine ⟨e, (mem_brokenCircuitEdges_iff H _ e).mpr ?_⟩
      exact (brokenCircuitEligible_toggle_iff H G e e he le_rfl).2
        (leastBrokenCircuitEdge_eligible H G h)
    leastBrokenCircuitEdge H (toggleEdgeGraph G e) h' = e := by
  classical
  dsimp only
  let e := leastBrokenCircuitEdge H G h
  have he : ¬e.IsDiag := leastBrokenCircuitEdge_not_isDiag H G h
  have heEligible : brokenCircuitEligible H G e :=
    leastBrokenCircuitEdge_eligible H G h
  have heToggle : brokenCircuitEligible H (toggleEdgeGraph G e) e :=
    (brokenCircuitEligible_toggle_iff H G e e he le_rfl).2 heEligible
  let h' : (brokenCircuitEdges H (toggleEdgeGraph G e)).Nonempty :=
    ⟨e, (mem_brokenCircuitEdges_iff H _ e).mpr heToggle⟩
  change leastBrokenCircuitEdge H (toggleEdgeGraph G e) h' = e
  apply (Finset.min'_eq_iff _ h' e).2
  refine ⟨(mem_brokenCircuitEdges_iff H _ e).mpr heToggle, ?_⟩
  intro f hf
  by_contra hef
  have hfe : f < e := lt_of_not_ge hef
  have hfEligibleToggle :
      brokenCircuitEligible H (toggleEdgeGraph G e) f :=
    (mem_brokenCircuitEdges_iff H _ f).mp hf
  have hfEligible : brokenCircuitEligible H G f :=
    (brokenCircuitEligible_toggle_iff H G e f he hfe.le).mp
      hfEligibleToggle
  have hfmem : f ∈ brokenCircuitEdges H G :=
    (mem_brokenCircuitEdges_iff H G f).mpr hfEligible
  exact (not_lt_of_ge (Finset.min'_le _ f hfmem)) hfe

/-- The broken-circuit toggle, with its chosen edge. -/
noncomputable def brokenCircuitToggle (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) : SimpleGraph V :=
  toggleEdgeGraph G (leastBrokenCircuitEdge H G h)

theorem brokenCircuitToggle_edges_nonempty (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    (brokenCircuitEdges H (brokenCircuitToggle H G h)).Nonempty := by
  let e := leastBrokenCircuitEdge H G h
  have he := leastBrokenCircuitEdge_not_isDiag H G h
  refine ⟨e, (mem_brokenCircuitEdges_iff H _ e).mpr ?_⟩
  exact (brokenCircuitEligible_toggle_iff H G e e he le_rfl).2
    (leastBrokenCircuitEdge_eligible H G h)

/-- Toggling twice returns the original graph. -/
theorem brokenCircuitToggle_involution (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    brokenCircuitToggle H (brokenCircuitToggle H G h)
      (brokenCircuitToggle_edges_nonempty H G h) = G := by
  classical
  let e := leastBrokenCircuitEdge H G h
  have he : ¬e.IsDiag := leastBrokenCircuitEdge_not_isDiag H G h
  have hleast := leastBrokenCircuitEdge_toggle_eq H G h
  simp only [brokenCircuitToggle]
  change toggleEdgeGraph (toggleEdgeGraph G e)
    (leastBrokenCircuitEdge H (toggleEdgeGraph G e)
      (brokenCircuitToggle_edges_nonempty H G h)) = G
  have hchosen : leastBrokenCircuitEdge H (toggleEdgeGraph G e)
      (brokenCircuitToggle_edges_nonempty H G h) = e := by
    exact hleast
  rw [hchosen]
  exact toggleEdgeGraph_toggleEdgeGraph G e he

omit [Fintype V] [LinearOrder (Sym2 V)] in
theorem finset_symmDiff_singleton_eq (s : Finset (Sym2 V)) (e : Sym2 V) :
    s ∆ {e} = if e ∈ s then s.erase e else insert e s := by
  classical
  split_ifs with he
  · ext f
    simp only [Finset.mem_symmDiff, Finset.mem_singleton,
      Finset.mem_erase]
    aesop
  · ext f
    simp only [Finset.mem_symmDiff, Finset.mem_singleton,
      Finset.mem_insert]
    aesop

omit [LinearOrder (Sym2 V)] in
theorem toggleEdgeGraph_le {G H : SimpleGraph V} {e : Sym2 V}
    (he : ¬e.IsDiag) (hGH : G ≤ H) (heH : e ∈ H.edgeSet) :
    toggleEdgeGraph G e ≤ H := by
  classical
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset]
  rw [toggleEdgeGraph_edgeFinset G e he]
  intro f hf
  rw [Finset.mem_symmDiff] at hf
  rcases hf with hf | hf
  · exact SimpleGraph.edgeFinset_mono hGH hf.1
  · rw [Finset.mem_singleton.mp hf.1]
    rwa [SimpleGraph.mem_edgeFinset]

theorem brokenCircuitToggle_le {H G : SimpleGraph V}
    (h : (brokenCircuitEdges H G).Nonempty) (hGH : G ≤ H) :
    brokenCircuitToggle H G h ≤ H := by
  apply toggleEdgeGraph_le
    (leastBrokenCircuitEdge_not_isDiag H G h) hGH
  exact (leastBrokenCircuitEdge_eligible H G h).1

omit [LinearOrder (Sym2 V)] in
theorem toggleEdgeGraph_ne (G : SimpleGraph V) (e : Sym2 V)
    (he : ¬e.IsDiag) : toggleEdgeGraph G e ≠ G := by
  intro hEq
  have hedge : (toggleEdgeGraph G e).edgeFinset = G.edgeFinset := by
    rw [hEq]
  rw [toggleEdgeGraph_edgeFinset G e he,
    finset_symmDiff_singleton_eq] at hedge
  split_ifs at hedge with hemem
  · have hnot : e ∉ G.edgeFinset.erase e := by simp
    exact hnot (hedge.symm ▸ hemem)
  · have hins : e ∈ insert e G.edgeFinset := by simp
    exact hemem (hedge ▸ hins)

theorem brokenCircuitToggle_ne (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    brokenCircuitToggle H G h ≠ G :=
  toggleEdgeGraph_ne G _ (leastBrokenCircuitEdge_not_isDiag H G h)

omit [LinearOrder (Sym2 V)] in
/-- Toggling changes the parity of the edge count. -/
theorem neg_one_pow_card_add_toggle (G : SimpleGraph V) (e : Sym2 V)
    (he : ¬e.IsDiag) :
    (-1 : ℤ) ^ G.edgeFinset.card +
      (-1 : ℤ) ^ (toggleEdgeGraph G e).edgeFinset.card = 0 := by
  classical
  rw [toggleEdgeGraph_edgeFinset G e he,
    finset_symmDiff_singleton_eq]
  by_cases hemem : e ∈ G.edgeFinset
  · rw [if_pos hemem]
    have hcard := Finset.card_erase_add_one hemem
    rw [← hcard, pow_succ]
    ring
  · rw [if_neg hemem, Finset.card_insert_of_notMem hemem, pow_succ]
    ring

theorem brokenCircuitToggle_sign_cancel (H G : SimpleGraph V)
    (h : (brokenCircuitEdges H G).Nonempty) :
    (-1 : ℤ) ^ G.edgeFinset.card +
      (-1 : ℤ) ^ (brokenCircuitToggle H G h).edgeFinset.card = 0 :=
  neg_one_pow_card_add_toggle G _
    (leastBrokenCircuitEdge_not_isDiag H G h)

omit [DecidableEq V] [LinearOrder (Sym2 V)] in
theorem singletonEdgeGraph_edgeFinset (e : Sym2 V) (he : ¬e.IsDiag) :
    (singletonEdgeGraph e).edgeFinset = {e} := by
  classical
  ext f
  simp only [singletonEdgeGraph, SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff, Set.mem_singleton_iff,
    Sym2.mem_diagSet_iff_isDiag, Finset.mem_singleton]
  constructor
  · exact And.left
  · intro h
    simpa [h] using And.intro h he

omit [DecidableEq V] in
theorem lowerEdgeGraph_le (G : SimpleGraph V) (e : Sym2 V) :
    lowerEdgeGraph G e ≤ G := by
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset,
    lowerEdgeGraph_edgeFinset]
  exact Finset.filter_subset _ _

omit [DecidableEq V] [LinearOrder (Sym2 V)] in
theorem singletonEdgeGraph_le_of_mem {G : SimpleGraph V} {e : Sym2 V}
    (heG : e ∈ G.edgeFinset) : singletonEdgeGraph e ≤ G := by
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset,
    singletonEdgeGraph_edgeFinset e
      (G.not_isDiag_of_mem_edgeFinset heG)]
  simpa using heG

omit [DecidableEq V] in
theorem lower_sup_singleton_le_of_mem {G : SimpleGraph V} {e : Sym2 V}
    (heG : e ∈ G.edgeFinset) :
    lowerEdgeGraph G e ⊔ singletonEdgeGraph e ≤ G := by
  rw [sup_le_iff]
  exact ⟨lowerEdgeGraph_le G e, singletonEdgeGraph_le_of_mem heG⟩

omit [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)] in
/-- A version of edge deletion that accepts an unordered edge directly. -/
theorem connected_deleteEdges_singleton_of_not_isBridge
    {G : SimpleGraph V} (hG : G.Connected) {e : Sym2 V}
    (he : ¬G.IsBridge e) : (G.deleteEdges {e}).Connected := by
  induction e using Sym2.inductionOn with
  | _ x y => exact hG.connected_delete_edge_of_not_isBridge he

omit [LinearOrder (Sym2 V)] in
theorem toggleEdgeGraph_eq_deleteEdges_of_mem (G : SimpleGraph V)
    (e : Sym2 V) (he : ¬e.IsDiag) (hemem : e ∈ G.edgeFinset) :
    toggleEdgeGraph G e = G.deleteEdges {e} := by
  classical
  apply SimpleGraph.edgeFinset_inj.mp
  rw [toggleEdgeGraph_edgeFinset G e he,
    finset_symmDiff_singleton_eq, if_pos hemem]
  have hset : ({e} : Set (Sym2 V)) =
      ↑({e} : Finset (Sym2 V)) := by ext; simp
  rw [hset, SimpleGraph.edgeFinset_deleteEdges, Finset.erase_eq]

omit [LinearOrder (Sym2 V)] in
theorem le_toggleEdgeGraph_of_not_mem (G : SimpleGraph V) (e : Sym2 V)
    (he : ¬e.IsDiag) (hemem : e ∉ G.edgeFinset) :
    G ≤ toggleEdgeGraph G e := by
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset,
    toggleEdgeGraph_edgeFinset G e he,
    finset_symmDiff_singleton_eq, if_neg hemem]
  exact Finset.subset_insert e G.edgeFinset

/-- Toggling an eligible edge preserves connectedness.  If the edge was
absent this is monotonicity; if it was present, the smaller-edge cycle proves
that it was not a bridge. -/
theorem toggleEdgeGraph_connected_of_eligible {H G : SimpleGraph V}
    {e : Sym2 V} (hG : G.Connected) (helig : brokenCircuitEligible H G e) :
    (toggleEdgeGraph G e).Connected := by
  classical
  have he : ¬e.IsDiag := H.not_isDiag_of_mem_edgeSet helig.1
  by_cases hemem : e ∈ G.edgeFinset
  · rcases helig.2 with ⟨v, c, hc, hec⟩
    have hsub : lowerEdgeGraph G e ⊔ singletonEdgeGraph e ≤ G :=
      lower_sup_singleton_le_of_mem hemem
    have hsubEdges :
        (lowerEdgeGraph G e ⊔ singletonEdgeGraph e).edgeSet ⊆ G.edgeSet := by
      rwa [SimpleGraph.edgeSet_subset_edgeSet]
    let cG : G.Walk v v := c.transfer G fun f hf ↦
      hsubEdges (c.edges_subset_edgeSet hf)
    have hcG : cG.IsCycle := by
      exact hc.transfer _
    have hecG : e ∈ cG.edges := by
      simpa only [cG, SimpleGraph.Walk.edges_transfer] using hec
    have hnotBridge : ¬G.IsBridge e := by
      intro hbridge
      exact (SimpleGraph.isBridge_iff_mem_and_forall_cycle_notMem.mp
        hbridge).2 cG hcG hecG
    rw [toggleEdgeGraph_eq_deleteEdges_of_mem G e he hemem]
    exact connected_deleteEdges_singleton_of_not_isBridge hG hnotBridge
  · exact hG.mono (le_toggleEdgeGraph_of_not_mem G e he hemem)

theorem brokenCircuitToggle_connected {H G : SimpleGraph V}
    (h : (brokenCircuitEdges H G).Nonempty) (hG : G.Connected) :
    (brokenCircuitToggle H G h).Connected :=
  toggleEdgeGraph_connected_of_eligible hG
    (leastBrokenCircuitEdge_eligible H G h)

/-- Every cyclic subgraph has an eligible edge: take the largest edge on a
cycle.  All other cycle edges are then strictly smaller. -/
theorem brokenCircuitEdges_nonempty_of_not_isAcyclic
    {H G : SimpleGraph V} (hGH : G ≤ H) (hcyc : ¬G.IsAcyclic) :
    (brokenCircuitEdges H G).Nonempty := by
  classical
  simp only [SimpleGraph.IsAcyclic] at hcyc
  push_neg at hcyc
  obtain ⟨v, c, hc⟩ := hcyc
  have hedgesne : c.edges ≠ [] :=
    SimpleGraph.Walk.edges_eq_nil.not.mpr hc.not_nil
  have hfin : c.edges.toFinset.Nonempty :=
    (List.toFinset_nonempty_iff c.edges).mpr hedgesne
  let e : Sym2 V := c.edges.toFinset.max' hfin
  have hecFin : e ∈ c.edges.toFinset := Finset.max'_mem _ _
  have hec : e ∈ c.edges := by simpa [e] using hecFin
  have heGset : e ∈ G.edgeSet := c.edges_subset_edgeSet hec
  have heHset : e ∈ H.edgeSet := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet] at hGH
    exact hGH heGset
  let K : SimpleGraph V := lowerEdgeGraph G e ⊔ singletonEdgeGraph e
  have htransfer : ∀ f, f ∈ c.edges → f ∈ K.edgeSet := by
    intro f hf
    have hfFin : f ∈ c.edges.toFinset := by simpa using hf
    have hfle : f ≤ e := Finset.le_max' _ _ hfFin
    by_cases hfe : f = e
    · subst f
      have heSingleton : e ∈ (singletonEdgeGraph e).edgeSet := by
        rw [← SimpleGraph.mem_edgeFinset,
          singletonEdgeGraph_edgeFinset e
            (G.not_isDiag_of_mem_edgeSet heGset)]
        simp
      have hsingleEdges : (singletonEdgeGraph e).edgeSet ⊆ K.edgeSet := by
        rw [SimpleGraph.edgeSet_subset_edgeSet]
        exact le_sup_right
      exact hsingleEdges heSingleton
    · have hflt : f < e := lt_of_le_of_ne hfle hfe
      have hfG : f ∈ G.edgeFinset := by
        exact SimpleGraph.mem_edgeFinset.mpr (c.edges_subset_edgeSet hf)
      have hfLower : f ∈ (lowerEdgeGraph G e).edgeSet := by
        rw [← SimpleGraph.mem_edgeFinset, lowerEdgeGraph_edgeFinset]
        exact Finset.mem_filter.mpr ⟨hfG, hflt⟩
      have hlowerEdges : (lowerEdgeGraph G e).edgeSet ⊆ K.edgeSet := by
        rw [SimpleGraph.edgeSet_subset_edgeSet]
        exact le_sup_left
      exact hlowerEdges hfLower
  let cK : K.Walk v v := c.transfer K htransfer
  have hcK : cK.IsCycle := hc.transfer htransfer
  have hecK : e ∈ cK.edges := by
    simpa only [cK, SimpleGraph.Walk.edges_transfer] using hec
  refine ⟨e, (mem_brokenCircuitEdges_iff H G e).mpr ?_⟩
  exact ⟨heHset, v, cK, hcK, hecK⟩

theorem isTree_of_connected_of_brokenCircuitEdges_eq_empty
    {H G : SimpleGraph V} (hG : G.Connected) (hGH : G ≤ H)
    (hempty : brokenCircuitEdges H G = ∅) : G.IsTree := by
  refine ⟨hG, ?_⟩
  by_contra hcyc
  have hne := brokenCircuitEdges_nonempty_of_not_isAcyclic hGH hcyc
  rw [hempty] at hne
  exact Finset.not_nonempty_empty hne

/-- Connected spanning subgraphs of `H`. -/
noncomputable def connectedGraphFamily (H : SimpleGraph V) :
    Finset (SimpleGraph V) := by
  classical
  exact Finset.univ.filter fun G : SimpleGraph V ↦ G.Connected ∧ G ≤ H

/-- Connected spanning subgraphs of `H` with an eligible broken-circuit
edge. -/
noncomputable def cancellableConnectedGraphs (H : SimpleGraph V) :
    Finset (SimpleGraph V) := by
  classical
  exact (connectedGraphFamily H).filter fun G ↦
      (brokenCircuitEdges H G).Nonempty

/-- Connected spanning subgraphs left unpaired by the involution. -/
noncomputable def unpairedConnectedGraphs (H : SimpleGraph V) :
    Finset (SimpleGraph V) := by
  classical
  exact (connectedGraphFamily H).filter fun G ↦
      ¬(brokenCircuitEdges H G).Nonempty

omit [LinearOrder (Sym2 V)] in
theorem mem_connectedGraphFamily_iff (H G : SimpleGraph V) :
    G ∈ connectedGraphFamily H ↔ G.Connected ∧ G ≤ H := by
  classical
  simp [connectedGraphFamily]

theorem mem_cancellableConnectedGraphs_iff (H G : SimpleGraph V) :
    G ∈ cancellableConnectedGraphs H ↔
      G.Connected ∧ G ≤ H ∧ (brokenCircuitEdges H G).Nonempty := by
  classical
  rw [cancellableConnectedGraphs, Finset.mem_filter,
    mem_connectedGraphFamily_iff]
  tauto

theorem mem_unpairedConnectedGraphs_iff (H G : SimpleGraph V) :
    G ∈ unpairedConnectedGraphs H ↔
      G.Connected ∧ G ≤ H ∧ ¬(brokenCircuitEdges H G).Nonempty := by
  classical
  rw [unpairedConnectedGraphs, Finset.mem_filter,
    mem_connectedGraphFamily_iff]
  tauto

/-- The cyclic part of the alternating connected-graph sum cancels in
pairs. -/
theorem cancellableConnectedGraphs_alternating_sum_eq_zero
    (H : SimpleGraph V) :
    ∑ G ∈ cancellableConnectedGraphs H,
      (-1 : ℤ) ^ G.edgeFinset.card = 0 := by
  classical
  apply Finset.sum_involution
    (fun G hG ↦ brokenCircuitToggle H G
      ((mem_cancellableConnectedGraphs_iff H G).mp hG).2.2)
  · intro G hG
    exact brokenCircuitToggle_sign_cancel H G
      ((mem_cancellableConnectedGraphs_iff H G).mp hG).2.2
  · intro G hG hsign
    exact brokenCircuitToggle_ne H G
      ((mem_cancellableConnectedGraphs_iff H G).mp hG).2.2
  · intro G hG
    exact brokenCircuitToggle_involution H G
      ((mem_cancellableConnectedGraphs_iff H G).mp hG).2.2
  · intro G hG
    have hdata := (mem_cancellableConnectedGraphs_iff H G).mp hG
    apply (mem_cancellableConnectedGraphs_iff H _).mpr
    exact ⟨brokenCircuitToggle_connected hdata.2.2 hdata.1,
      brokenCircuitToggle_le hdata.2.2 hdata.2.1,
      brokenCircuitToggle_edges_nonempty H G hdata.2.2⟩

omit [LinearOrder (Sym2 V)] in
theorem ursellCoefficient_eq_connectedGraphSum (H : SimpleGraph V) :
    ursellCoefficient H =
      ∑ G ∈ connectedGraphFamily H,
        (-1 : ℤ) ^ G.edgeFinset.card := by
  classical
  rw [ursellCoefficient, connectedGraphFamily]
  rw [Finset.sum_ite]
  simp

theorem connectedGraphSum_eq_cancellable_add_unpaired
    (H : SimpleGraph V) :
    (∑ G ∈ connectedGraphFamily H,
        (-1 : ℤ) ^ G.edgeFinset.card) =
      (∑ G ∈ cancellableConnectedGraphs H,
        (-1 : ℤ) ^ G.edgeFinset.card) +
      ∑ G ∈ unpairedConnectedGraphs H,
        (-1 : ℤ) ^ G.edgeFinset.card := by
  classical
  rw [cancellableConnectedGraphs, unpairedConnectedGraphs]
  exact (Finset.sum_filter_add_sum_filter_not
    (connectedGraphFamily H)
    (fun G : SimpleGraph V ↦ (brokenCircuitEdges H G).Nonempty)
    (fun G ↦ (-1 : ℤ) ^ G.edgeFinset.card)).symm

theorem unpairedConnectedGraph_isTree {H G : SimpleGraph V}
    (hG : G ∈ unpairedConnectedGraphs H) : G.IsTree := by
  have hdata := (mem_unpairedConnectedGraphs_iff H G).mp hG
  apply isTree_of_connected_of_brokenCircuitEdges_eq_empty
    hdata.1 hdata.2.1
  exact Finset.not_nonempty_iff_eq_empty.mp hdata.2.2

theorem unpairedEdgeFinsets_subset_spanningTreeEdgeFamily
    (H : SimpleGraph V) :
    (unpairedConnectedGraphs H).image (fun G ↦ G.edgeFinset) ⊆
      spanningTreeEdgeFamily H := by
  classical
  intro s hs
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hs
  rw [spanningTreeEdgeFamily, Finset.mem_image]
  let T : LabelledTree V := ⟨G, unpairedConnectedGraph_isTree hG⟩
  refine ⟨T, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
  exact (mem_unpairedConnectedGraphs_iff H G).mp hG |>.2.1

theorem card_unpairedConnectedGraphs_le_spanningTreeEdgeFamily
    (H : SimpleGraph V) :
    (unpairedConnectedGraphs H).card ≤ (spanningTreeEdgeFamily H).card := by
  classical
  calc
    (unpairedConnectedGraphs H).card =
        ((unpairedConnectedGraphs H).image
          (fun G ↦ G.edgeFinset)).card := by
      symm
      apply Finset.card_image_iff.mpr
      intro G hG K hK hGK
      exact SimpleGraph.edgeFinset_inj.mp hGK
    _ ≤ (spanningTreeEdgeFamily H).card :=
      Finset.card_le_card
        (unpairedEdgeFinsets_subset_spanningTreeEdgeFamily H)

theorem abs_unpairedConnectedGraphs_sum_le_card (H : SimpleGraph V) :
    |∑ G ∈ unpairedConnectedGraphs H,
        (-1 : ℤ) ^ G.edgeFinset.card| ≤
      (unpairedConnectedGraphs H).card := by
  calc
    |∑ G ∈ unpairedConnectedGraphs H,
        (-1 : ℤ) ^ G.edgeFinset.card| ≤
        ∑ G ∈ unpairedConnectedGraphs H,
          |(-1 : ℤ) ^ G.edgeFinset.card| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _G ∈ unpairedConnectedGraphs H, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro G hG
      rw [abs_neg_one_pow]
    _ = (unpairedConnectedGraphs H).card := by simp

/-- Whitney's broken-circuit involution proves the pointwise tree-graph
inequality over the integers. -/
theorem abs_ursellCoefficient_le_spanningTreeEdgeFamily
    (H : SimpleGraph V) :
    |ursellCoefficient H| ≤ (spanningTreeEdgeFamily H).card := by
  rw [ursellCoefficient_eq_connectedGraphSum,
    connectedGraphSum_eq_cancellable_add_unpaired,
    cancellableConnectedGraphs_alternating_sum_eq_zero, zero_add]
  exact (abs_unpairedConnectedGraphs_sum_le_card H).trans
    (by exact_mod_cast
      card_unpairedConnectedGraphs_le_spanningTreeEdgeFamily H)

/-- Pointwise Penrose inequality for any finite vertex type equipped with an
edge order. -/
theorem hasPointwiseTreeGraphBound_of_edgeLinearOrder :
    HasPointwiseTreeGraphBound V := by
  intro H
  rw [spanningTreeIndicatorSum_eq_card_edgeFamily]
  have h := abs_ursellCoefficient_le_spanningTreeEdgeFamily H
  exact_mod_cast h

/-- The required pointwise tree-graph inequality on `Fin r`; an arbitrary
edge order is transported from a finite ordinal. -/
theorem hasPointwiseTreeGraphBound_fin (r : ℕ) :
    HasPointwiseTreeGraphBound (Fin r) := by
  let q : Sym2 (Fin r) ≃ Fin (Fintype.card (Sym2 (Fin r))) :=
    Fintype.equivFin (Sym2 (Fin r))
  letI : LinearOrder (Sym2 (Fin r)) := LinearOrder.lift' q q.injective
  exact hasPointwiseTreeGraphBound_of_edgeLinearOrder

/-- Unconditional weighted tree-graph estimate, with no Penrose hypothesis
left in the statement. -/
theorem ursellActivitySum_le_pow_unconditional
    {α : Type*} [Fintype α] {r : ℕ}
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r) :
    (∑ x : Fin r → α,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, a (x i)) ≤
      (r : ℝ) ^ r * (W * Δ ^ (r - 1)) :=
  ursellActivitySum_le_pow R hR a ha hW hΔ hΔ0 hr
    (hasPointwiseTreeGraphBound_fin r)

end LatinRectangles
