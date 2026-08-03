import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The finite labelled moment--cumulant decomposition

We first formalize the elementary pointed-block bijection behind the
exponential formula: a partition of a nonempty finite label set is uniquely
the block containing a distinguished label together with a partition of its
complement.  Subsequent coefficient identities use this bijection rather
than quoting an informal species argument.
-/

open scoped BigOperators

namespace LatinRectangles

abbrev TypePartition (V : Type*) [Fintype V] [DecidableEq V] :=
  Finpartition (Finset.univ : Finset V)

/-- A nonempty distinguished block and a partition of its complement. -/
abbrev PointedPartitionData (V : Type*) [Fintype V] [DecidableEq V] (v : V) :=
  Σ B : {B : Finset V // v ∈ B},
    Finpartition ((Finset.univ : Finset V) \ B.1)

theorem parts_avoid_part {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (v : V) :
    (P.avoid (P.part v)).parts = P.parts.erase (P.part v) := by
  ext C
  simp only [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨D, hDP, hDnot, hDC⟩
    have hBmem : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
    have hne : D ≠ P.part v := by
      intro h
      subst D
      exact hDnot (fun _ hx ↦ hx)
    have hdisj : Disjoint D (P.part v) := P.disjoint hDP hBmem hne
    have hdiff : D \ P.part v = D := Finset.sdiff_eq_self_of_disjoint hdisj
    have hCD : C = D := hDC.symm.trans hdiff
    rw [hCD]
    exact ⟨hne, hDP⟩
  · rintro ⟨hCne, hCP⟩
    have hBmem : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
    have hdisj : Disjoint C (P.part v) := P.disjoint hCP hBmem hCne
    refine ⟨C, hCP, ?_, ?_⟩
    · intro hsub
      have : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hxB := hsub hx
        exact Finset.disjoint_left.mp hdisj hx hxB
      exact P.ne_empty hCP this
    · exact Finset.sdiff_eq_self_of_disjoint hdisj

theorem parts_eq_insert_part_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (v : V) :
    P.parts = insert (P.part v) (P.avoid (P.part v)).parts := by
  rw [parts_avoid_part]
  exact (Finset.insert_erase (P.part_mem.mpr (Finset.mem_univ v))).symm

/-- Reinsert the distinguished block into the complement partition. -/
noncomputable def reassemblePointedPartition {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    TypePartition V := by
  let B : Finset V := d.1.1
  have hvB : v ∈ B := d.1.2
  have hBne : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hvB⟩
  have hdisj : Disjoint ((Finset.univ : Finset V) \ B) B := by
    exact Finset.sdiff_disjoint
  have hunion : ((Finset.univ : Finset V) \ B) ∪ B = Finset.univ := by
    ext x
    simp
  exact d.2.extend hBne hdisj hunion

@[simp] theorem reassemblePointedPartition_parts {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    (reassemblePointedPartition v d).parts = insert d.1.1 d.2.parts := by
  simp [reassemblePointedPartition]

theorem reassemblePointedPartition_part {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    (reassemblePointedPartition v d).part v = d.1.1 := by
  exact (reassemblePointedPartition v d).part_eq_of_mem (by simp) d.1.2

theorem reassemblePointedPartition_avoid {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    (reassemblePointedPartition v d).avoid d.1.1 = d.2 := by
  apply Finpartition.ext
  conv_lhs =>
    rw [← reassemblePointedPartition_part v d]
  rw [parts_avoid_part]
  simp only [reassemblePointedPartition_parts]
  rw [reassemblePointedPartition_part]
  have hnot : d.1.1 ∉ d.2.parts := by
    intro hmem
    have hsub := d.2.le hmem
    have hvcomp : v ∈ (Finset.univ : Finset V) \ d.1.1 := hsub d.1.2
    exact (Finset.mem_sdiff.mp hvcomp).2 d.1.2
  rw [Finset.erase_insert]
  exact hnot

/-- The exact pointed-block equivalence for finite set partitions. -/
noncomputable def pointedPartitionEquiv {V : Type*} [Fintype V]
    [DecidableEq V] (v : V) :
    TypePartition V ≃ PointedPartitionData V v where
  toFun P := ⟨⟨P.part v, P.mem_part (Finset.mem_univ v)⟩,
    P.avoid (P.part v)⟩
  invFun := reassemblePointedPartition v
  left_inv P := by
    apply Finpartition.ext
    simp only [reassemblePointedPartition_parts]
    rw [← parts_eq_insert_part_avoid]
  right_inv d := by
    let hfst :
        (⟨(reassemblePointedPartition v d).part v,
          (reassemblePointedPartition v d).mem_part (Finset.mem_univ v)⟩ :
            {B : Finset V // v ∈ B}) = d.1 := by
      apply Subtype.ext
      exact reassemblePointedPartition_part v d
    refine Sigma.ext hfst ?_
    change (reassemblePointedPartition v d).avoid
      ((reassemblePointedPartition v d).part v) ≍ d.2
    rw [reassemblePointedPartition_part]
    exact heq_of_eq (reassemblePointedPartition_avoid v d)

/-- Product of a cardinality-dependent block weight over a finite
partition. -/
noncomputable def finpartitionWeight {V : Type*} [DecidableEq V]
    (b : ℕ → ℝ) {s : Finset V} (P : Finpartition s) : ℝ :=
  ∏ B ∈ P.parts, b B.card

/-- Sum of the block product over every partition of `s`. -/
noncomputable def finpartitionMoment {V : Type*} [DecidableEq V]
    (b : ℕ → ℝ) (s : Finset V) : ℝ :=
  ∑ P : Finpartition s, finpartitionWeight b P

/-- Relabelling vertices by an equivalence gives an order isomorphism of
their finite-subset lattices. -/
def finsetOrderIsoOfEquiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) : Finset V ≃o Finset W where
  toEquiv := e.finsetCongr
  map_rel_iff' := by
    intro A B
    simp

/-- Relabel every block of a partition. -/
noncomputable def finpartitionMapEquiv {V W : Type*}
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (s : Finset V) :
    Finpartition s ≃ Finpartition (s.map e.toEmbedding) where
  toFun P := P.map (finsetOrderIsoOfEquiv e)
  invFun Q :=
    (Q.map (finsetOrderIsoOfEquiv e).symm).copy (by
      simp [finsetOrderIsoOfEquiv, Finset.map_map])
  left_inv P := by
    apply Finpartition.ext
    simp only [Finpartition.parts_map, Finpartition.copy_parts, Finset.map_map]
    let E : Finset V ↪ Finset V :=
      ((↑(finsetOrderIsoOfEquiv e) : Finset V ≃ Finset W).toEmbedding.trans
        (↑(finsetOrderIsoOfEquiv e).symm : Finset W ≃ Finset V).toEmbedding)
    have hE : E = Function.Embedding.refl (Finset V) := by
      ext A x
      simp [E, finsetOrderIsoOfEquiv]
    rw [show ((↑(finsetOrderIsoOfEquiv e) : Finset V ≃ Finset W).toEmbedding.trans
        (↑(finsetOrderIsoOfEquiv e).symm : Finset W ≃ Finset V).toEmbedding) = E by rfl, hE]
    simp
  right_inv Q := by
    apply Finpartition.ext
    simp only [Finpartition.parts_map, Finpartition.copy_parts, Finset.map_map]
    let E : Finset W ↪ Finset W :=
      ((↑(finsetOrderIsoOfEquiv e).symm : Finset W ≃ Finset V).toEmbedding.trans
        (↑(finsetOrderIsoOfEquiv e) : Finset V ≃ Finset W).toEmbedding)
    have hE : E = Function.Embedding.refl (Finset W) := by
      ext A x
      simp [E, finsetOrderIsoOfEquiv]
    rw [show ((↑(finsetOrderIsoOfEquiv e).symm : Finset W ≃ Finset V).toEmbedding.trans
        (↑(finsetOrderIsoOfEquiv e) : Finset V ≃ Finset W).toEmbedding) = E by rfl, hE]
    simp

theorem finpartitionWeight_map {V W : Type*}
    [DecidableEq V] [DecidableEq W] (b : ℕ → ℝ) (e : V ≃ W)
    {s : Finset V} (P : Finpartition s) :
    finpartitionWeight b ((finpartitionMapEquiv e s) P) =
      finpartitionWeight b P := by
  unfold finpartitionWeight finpartitionMapEquiv
  change (∏ B ∈ P.parts.map (finsetOrderIsoOfEquiv e).toEmbedding,
      b B.card) = ∏ B ∈ P.parts, b B.card
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro B hB
  congr 1
  exact Finset.card_map e.toEmbedding

theorem finpartitionMoment_map {V W : Type*}
    [DecidableEq V] [DecidableEq W] (b : ℕ → ℝ) (e : V ≃ W)
    (s : Finset V) :
    finpartitionMoment b (s.map e.toEmbedding) = finpartitionMoment b s := by
  unfold finpartitionMoment
  symm
  apply Fintype.sum_equiv (finpartitionMapEquiv e s)
  intro P
  exact (finpartitionWeight_map b e P).symm

/-- On a fixed finite ambient type, the partition moment depends only on
the cardinality of the label set. -/
theorem finpartitionMoment_eq_of_card_eq {V : Type*} [Fintype V]
    [DecidableEq V] (b : ℕ → ℝ) {s t : Finset V}
    (hcard : s.card = t.card) :
    finpartitionMoment b s = finpartitionMoment b t := by
  classical
  let e₀ : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simpa using hcard)
  let f : V → V := fun x ↦ if hx : x ∈ s then (e₀ ⟨x, hx⟩).1 else x
  have hfinj : Set.InjOn f (s : Set V) := by
    intro x hx y hy hxy
    have hxF : x ∈ s := hx
    have hyF : y ∈ s := hy
    have hxy' : (e₀ ⟨x, hx⟩).1 = (e₀ ⟨y, hy⟩).1 := by
      dsimp [f] at hxy
      rw [dif_pos hxF, dif_pos hyF] at hxy
      exact hxy
    have he : e₀ ⟨x, hx⟩ = e₀ ⟨y, hy⟩ := Subtype.ext hxy'
    exact congrArg Subtype.val (e₀.injective he)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (α := V) (β := V) (t := (Finset.univ : Finset V))
    (by simp) (s := s) (f := f) (by simp) hfinj
  let eu : ↥(Finset.univ : Finset V) ≃ V :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : V ≃ V := g.trans eu
  have hσ (x : V) (hx : x ∈ s) : σ x = f x := by
    exact hg x hx
  have hmapSub : s.map σ.toEmbedding ⊆ t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change σ x ∈ t
    rw [hσ x hx]
    simp only [f, dif_pos hx]
    exact (e₀ ⟨x, hx⟩).2
  have hmap : s.map σ.toEmbedding = t := by
    apply Finset.eq_of_subset_of_card_le hmapSub
    simp [hcard]
  calc
    finpartitionMoment b s = finpartitionMoment b (s.map σ.toEmbedding) :=
      (finpartitionMoment_map b σ s).symm
    _ = finpartitionMoment b t := congrArg (finpartitionMoment b) hmap

theorem finpartitionWeight_reassemble {V : Type*} [Fintype V]
    [DecidableEq V] (b : ℕ → ℝ) (v : V) (d : PointedPartitionData V v) :
    finpartitionWeight b (reassemblePointedPartition v d) =
      b d.1.1.card * finpartitionWeight b d.2 := by
  have hnot : d.1.1 ∉ d.2.parts := by
    intro hmem
    have hsub := d.2.le hmem
    have hvcomp : v ∈ (Finset.univ : Finset V) \ d.1.1 := hsub d.1.2
    exact (Finset.mem_sdiff.mp hvcomp).2 d.1.2
  unfold finpartitionWeight
  rw [reassemblePointedPartition_parts]
  rw [Finset.prod_insert hnot]

/-- Pointed-block recurrence before grouping blocks by cardinality. -/
theorem finpartitionMoment_eq_pointed_sum {V : Type*} [Fintype V]
    [DecidableEq V] (b : ℕ → ℝ) (v : V) :
    finpartitionMoment b (Finset.univ : Finset V) =
      ∑ B : {B : Finset V // v ∈ B},
        b B.1.card * finpartitionMoment b
          ((Finset.univ : Finset V) \ B.1) := by
  classical
  rw [finpartitionMoment]
  calc
    (∑ P : TypePartition V, finpartitionWeight b P) =
        ∑ d : PointedPartitionData V v,
          finpartitionWeight b (reassemblePointedPartition v d) := by
      apply Fintype.sum_equiv (pointedPartitionEquiv v)
      intro P
      exact congrArg (finpartitionWeight b)
        ((pointedPartitionEquiv v).left_inv P).symm
    _ = ∑ B : {B : Finset V // v ∈ B},
        ∑ Q : Finpartition ((Finset.univ : Finset V) \ B.1),
          finpartitionWeight b (reassemblePointedPartition v ⟨B, Q⟩) := by
      rw [Fintype.sum_sigma]
    _ = ∑ B : {B : Finset V // v ∈ B},
        b B.1.card * finpartitionMoment b
          ((Finset.univ : Finset V) \ B.1) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [finpartitionMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      exact finpartitionWeight_reassemble b v ⟨B, Q⟩

/-! ## The same pointed decomposition for an arbitrary ambient finset -/

abbrev PointedFinpartitionData {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) :=
  Σ B : {B : Finset V // v ∈ B ∧ B ⊆ s}, Finpartition (s \ B.1)

theorem parts_avoid_part_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset V} (P : Finpartition s) {v : V} (hv : v ∈ s) :
    (P.avoid (P.part v)).parts = P.parts.erase (P.part v) := by
  ext C
  simp only [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨D, hDP, hDnot, hDC⟩
    have hBmem : P.part v ∈ P.parts := P.part_mem.mpr hv
    have hne : D ≠ P.part v := by
      intro h
      subst D
      exact hDnot (fun _ hx ↦ hx)
    have hdisj : Disjoint D (P.part v) := P.disjoint hDP hBmem hne
    have hdiff : D \ P.part v = D := Finset.sdiff_eq_self_of_disjoint hdisj
    have hCD : C = D := hDC.symm.trans hdiff
    rw [hCD]
    exact ⟨hne, hDP⟩
  · rintro ⟨hCne, hCP⟩
    have hBmem : P.part v ∈ P.parts := P.part_mem.mpr hv
    have hdisj : Disjoint C (P.part v) := P.disjoint hCP hBmem hCne
    refine ⟨C, hCP, ?_, ?_⟩
    · intro hsub
      have : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        exact Finset.disjoint_left.mp hdisj hx (hsub hx)
      exact P.ne_empty hCP this
    · exact Finset.sdiff_eq_self_of_disjoint hdisj

theorem parts_eq_insert_part_avoid_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset V} (P : Finpartition s) {v : V} (hv : v ∈ s) :
    P.parts = insert (P.part v) (P.avoid (P.part v)).parts := by
  rw [parts_avoid_part_of_mem P hv]
  exact (Finset.insert_erase (P.part_mem.mpr hv)).symm

noncomputable def reassembleFinpartition {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) (d : PointedFinpartitionData s v) :
    Finpartition s := by
  let B : Finset V := d.1.1
  have hvB : v ∈ B := d.1.2.1
  have hBsub : B ⊆ s := d.1.2.2
  have hBne : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨v, hvB⟩
  have hdisj : Disjoint (s \ B) B := Finset.sdiff_disjoint
  have hunion : (s \ B) ∪ B = s := Finset.sdiff_union_of_subset hBsub
  exact d.2.extend hBne hdisj hunion

@[simp] theorem reassembleFinpartition_parts {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) (d : PointedFinpartitionData s v) :
    (reassembleFinpartition s v d).parts = insert d.1.1 d.2.parts := by
  simp [reassembleFinpartition]

theorem reassembleFinpartition_part {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) (d : PointedFinpartitionData s v) :
    (reassembleFinpartition s v d).part v = d.1.1 := by
  exact (reassembleFinpartition s v d).part_eq_of_mem (by simp) d.1.2.1

theorem reassembleFinpartition_avoid {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) (d : PointedFinpartitionData s v) :
    (reassembleFinpartition s v d).avoid d.1.1 = d.2 := by
  apply Finpartition.ext
  have hv : v ∈ s := d.1.2.2 d.1.2.1
  conv_lhs => rw [← reassembleFinpartition_part s v d]
  rw [parts_avoid_part_of_mem _ hv]
  simp only [reassembleFinpartition_parts]
  rw [reassembleFinpartition_part]
  have hnot : d.1.1 ∉ d.2.parts := by
    intro hmem
    have hsub := d.2.le hmem
    have hvcomp : v ∈ s \ d.1.1 := hsub d.1.2.1
    exact (Finset.mem_sdiff.mp hvcomp).2 d.1.2.1
  rw [Finset.erase_insert]
  exact hnot

noncomputable def pointedFinpartitionEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (v : V) (hv : v ∈ s) :
    Finpartition s ≃ PointedFinpartitionData s v where
  toFun P := ⟨⟨P.part v, P.mem_part hv, P.part_subset v⟩,
    P.avoid (P.part v)⟩
  invFun := reassembleFinpartition s v
  left_inv P := by
    apply Finpartition.ext
    simp only [reassembleFinpartition_parts]
    rw [← parts_eq_insert_part_avoid_of_mem P hv]
  right_inv d := by
    let hfst :
        (⟨(reassembleFinpartition s v d).part v,
          (reassembleFinpartition s v d).mem_part (d.1.2.2 d.1.2.1),
          (reassembleFinpartition s v d).part_subset v⟩ :
            {B : Finset V // v ∈ B ∧ B ⊆ s}) = d.1 := by
      apply Subtype.ext
      exact reassembleFinpartition_part s v d
    refine Sigma.ext hfst ?_
    change (reassembleFinpartition s v d).avoid
      ((reassembleFinpartition s v d).part v) ≍ d.2
    rw [reassembleFinpartition_part]
    exact heq_of_eq (reassembleFinpartition_avoid s v d)

theorem finpartitionWeight_reassembleFinpartition {V : Type*}
    [Fintype V] [DecidableEq V] (b : ℕ → ℝ) (s : Finset V) (v : V)
    (d : PointedFinpartitionData s v) :
    finpartitionWeight b (reassembleFinpartition s v d) =
      b d.1.1.card * finpartitionWeight b d.2 := by
  have hnot : d.1.1 ∉ d.2.parts := by
    intro hmem
    have hsub := d.2.le hmem
    have hvcomp : v ∈ s \ d.1.1 := hsub d.1.2.1
    exact (Finset.mem_sdiff.mp hvcomp).2 d.1.2.1
  unfold finpartitionWeight
  rw [reassembleFinpartition_parts]
  rw [Finset.prod_insert hnot]

theorem finpartitionMoment_eq_pointed_sum_of_mem {V : Type*}
    [Fintype V] [DecidableEq V] (b : ℕ → ℝ) (s : Finset V) (v : V) (hv : v ∈ s) :
    finpartitionMoment b s =
      ∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
        b B.1.card * finpartitionMoment b (s \ B.1) := by
  classical
  rw [finpartitionMoment]
  calc
    (∑ P : Finpartition s, finpartitionWeight b P) =
        ∑ d : PointedFinpartitionData s v,
          finpartitionWeight b (reassembleFinpartition s v d) := by
      apply Fintype.sum_equiv (pointedFinpartitionEquiv s v hv)
      intro P
      exact congrArg (finpartitionWeight b)
        ((pointedFinpartitionEquiv s v hv).left_inv P).symm
    _ = ∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
        ∑ Q : Finpartition (s \ B.1),
          finpartitionWeight b (reassembleFinpartition s v ⟨B, Q⟩) := by
      rw [Fintype.sum_sigma]
    _ = ∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
        b B.1.card * finpartitionMoment b (s \ B.1) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [finpartitionMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q hQ
      exact finpartitionWeight_reassembleFinpartition b s v ⟨B, Q⟩

/-! ## Cardinality-only form and the labelled recurrence -/

/-- Removing the distinguished point identifies blocks containing it with
subsets of the remaining label set. -/
def pointedBlockEquivPowerset {V : Type*} [DecidableEq V]
    (s : Finset V) (v : V) (hv : v ∈ s) :
    {B : Finset V // v ∈ B ∧ B ⊆ s} ≃
      ↑((s.erase v).powerset) where
  toFun B := ⟨B.1.erase v, by
    rw [Finset.mem_powerset]
    exact Finset.erase_subset_erase v B.2.2⟩
  invFun A := ⟨insert v A.1, Finset.mem_insert_self v A.1, by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Finset.mem_of_mem_erase
        ((Finset.mem_powerset.mp A.2) hx)⟩
  left_inv B := by
    apply Subtype.ext
    exact Finset.insert_erase B.2.1
  right_inv A := by
    apply Subtype.ext
    have hvA : v ∉ A.1 := by
      intro h
      have hh := (Finset.mem_powerset.mp A.2) h
      exact (Finset.mem_erase.mp hh).1 rfl
    exact Finset.erase_insert hvA

/-- The universal labelled partition moment, defined by its pointed-block
recurrence. -/
noncomputable def recursivePartitionMoment (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * b (k + 1) * recursivePartitionMoment b (n - k)
termination_by n => n
decreasing_by omega

/-- A block-weighted partition sum depends only on the cardinality of its
underlying finite set, and is given by the universal recurrence above. -/
theorem finpartitionMoment_eq_recursivePartitionMoment
    (b : ℕ → ℝ) {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) :
    finpartitionMoment b s = recursivePartitionMoment b s.card := by
  classical
  induction hN : s.card using Nat.strong_induction_on generalizing s with
  | h N ih =>
      rcases N with _ | n
      · have hs : s = ∅ := Finset.card_eq_zero.mp hN
        subst s
        letI : Subsingleton (Finpartition (∅ : Finset V)) :=
          ⟨fun P Q ↦ by
            apply Finpartition.ext
            rw [(Finpartition.parts_eq_empty_iff).mpr rfl,
              (Finpartition.parts_eq_empty_iff).mpr rfl]⟩
        letI : Unique (Finpartition (∅ : Finset V)) :=
          uniqueOfSubsingleton (Finpartition.empty (Finset V))
        rw [recursivePartitionMoment]
        unfold finpartitionMoment
        rw [Fintype.sum_unique]
        have hparts : (default : Finpartition (∅ : Finset V)).parts = ∅ :=
          (Finpartition.parts_eq_empty_iff).mpr rfl
        simp [finpartitionWeight, hparts]
      · have hsne : s.Nonempty := Finset.card_pos.mp (by omega : 0 < s.card)
        obtain ⟨v, hv⟩ := hsne
        rw [finpartitionMoment_eq_pointed_sum_of_mem b s v hv]
        rw [recursivePartitionMoment]
        let e := pointedBlockEquivPowerset s v hv
        calc
          (∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
              b B.1.card * finpartitionMoment b (s \ B.1)) =
            ∑ A : ↑((s.erase v).powerset),
              b (A.1.card + 1) *
                recursivePartitionMoment b (n - A.1.card) := by
            apply Fintype.sum_equiv e
            intro B
            have hcardB : B.1.card = (e B).1.card + 1 := by
              dsimp [e, pointedBlockEquivPowerset]
              rw [Finset.card_erase_of_mem B.2.1]
              have hpos : 0 < B.1.card := Finset.card_pos.mpr ⟨v, B.2.1⟩
              omega
            have hcardComp : (s \ B.1).card = n - (e B).1.card := by
              rw [Finset.card_sdiff]
              have hinter : B.1 ∩ s = B.1 := Finset.inter_eq_left.mpr B.2.2
              rw [hinter, hcardB, hN]
              omega
            rw [ih (s \ B.1).card (by rw [hcardComp]; omega)
              (s \ B.1) rfl]
            rw [hcardB, hcardComp]
          _ = ∑ A ∈ (s.erase v).powerset,
              b (A.card + 1) * recursivePartitionMoment b (n - A.card) := by
            simpa using Finset.sum_coe_sort ((s.erase v).powerset)
              (fun A ↦ b (A.card + 1) *
                recursivePartitionMoment b (n - A.card))
          _ = ∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * b (k + 1) *
                recursivePartitionMoment b (n - k) := by
            have hcardErase : (s.erase v).card = n := by
              rw [Finset.card_erase_of_mem hv, hN]
              omega
            have hp := Finset.sum_powerset_apply_card
              (fun k ↦ b (k + 1) * recursivePartitionMoment b (n - k))
              (x := s.erase v)
            rw [hcardErase] at hp
            simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using hp

/-! ## Coefficientwise moment--cumulant differential equation -/

/-- A sequence viewed as an ordinary formal power series.  Exponential
generating functions are obtained by passing the already divided
coefficients `a n / n!` to this constructor. -/
noncomputable def coefficientPowerSeries (a : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk a

@[simp] theorem coeff_coefficientPowerSeries (a : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (coefficientPowerSeries a) = a n := by
  simp [coefficientPowerSeries]

/-- The exact coefficient recurrence equivalent to `A' = B' A`. -/
def IsMomentCumulantRecurrence (a b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ,
    a (n + 1) * (n + 1 : ℝ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (b (ij.1 + 1) * (ij.1 + 1 : ℝ)) * a ij.2

/-- Exponential-generating-function coefficients of the universal
partition moments. -/
noncomputable def partitionMomentCoefficient
    (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  recursivePartitionMoment b n / (n.factorial : ℝ)

/-- Exponential-generating-function coefficients of the connected block
weights. -/
noncomputable def partitionCumulantCoefficient
    (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  b n / (n.factorial : ℝ)

/-- The pointed-block recurrence is exactly the coefficient recurrence
`A' = B' A` for the two exponential generating functions. -/
theorem partitionMoment_isMomentCumulantRecurrence (b : ℕ → ℝ) :
    IsMomentCumulantRecurrence (partitionMomentCoefficient b)
      (partitionCumulantCoefficient b) := by
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j ↦ (partitionCumulantCoefficient b (k + 1) * (k + 1 : ℝ)) *
      partitionMomentCoefficient b j)]
  unfold partitionMomentCoefficient partitionCumulantCoefficient
  rw [recursivePartitionMoment]
  have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hnsucc : (n + 1 : ℝ) ≠ 0 := by positivity
  calc
    (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * b (k + 1) *
            recursivePartitionMoment b (n - k)) /
          ((n + 1).factorial : ℝ) * (n + 1 : ℝ) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * b (k + 1) *
            recursivePartitionMoment b (n - k)) /
          (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    _ = ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * b (k + 1) *
            recursivePartitionMoment b (n - k)) /
              (n.factorial : ℝ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hchooseNat := Nat.choose_mul_factorial_mul_factorial hkn
      have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) *
          ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast hchooseNat
      have hkfac : (k.factorial : ℝ) ≠ 0 := by positivity
      have hnkfac : ((n - k).factorial : ℝ) ≠ 0 := by positivity
      have hksuccfac : ((k + 1).factorial : ℝ) =
          (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      rw [hksuccfac]
      field_simp [hkfac, hnkfac, hnfac]
      linear_combination
        (b (k + 1) * recursivePartitionMoment b (n - k)) * hchoose

theorem derivative_coefficientPowerSeries_eq_mul
    {a b : ℕ → ℝ} (h : IsMomentCumulantRecurrence a b) :
    PowerSeries.derivative ℝ (coefficientPowerSeries a) =
      PowerSeries.derivative ℝ (coefficientPowerSeries b) *
        coefficientPowerSeries a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  simp only [coeff_coefficientPowerSeries, PowerSeries.coeff_derivative]
  exact h n

/-- Conversely, the formal differential equation determines precisely the
labelled moment--cumulant recurrence coefficient by coefficient. -/
theorem isMomentCumulantRecurrence_of_derivative_eq_mul
    {a b : ℕ → ℝ}
    (h : PowerSeries.derivative ℝ (coefficientPowerSeries a) =
      PowerSeries.derivative ℝ (coefficientPowerSeries b) *
        coefficientPowerSeries a) :
    IsMomentCumulantRecurrence a b := by
  intro n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hn
  simpa only [coeff_coefficientPowerSeries, PowerSeries.coeff_derivative] using hn

end LatinRectangles
