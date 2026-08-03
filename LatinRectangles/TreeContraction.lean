import LatinRectangles.Cluster
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Prod.Lex
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Ordered tree contractions

An ordering of a rooted tree puts every parent before its child.  The last
vertex can then be summed out with one line-norm estimate.  Iterating gives
the `n s^(v-1)` tensor-network bound used in the spanning-tree contraction
argument.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Parent data for `v` non-root vertices.  Vertex `i+1` has a parent among
the preceding `i+1` vertices. -/
abbrev OrderedParents (v : ℕ) := ∀ i : Fin v, Fin (i.val + 1)

def orderedParentIndex {v : ℕ} (p : OrderedParents v) (i : Fin v) :
    Fin (v + 1) :=
  Fin.castLE (Nat.succ_le_succ i.isLt.le) (p i)

/-- A connected finite graph presented as a rooted tree order.  Only the
chosen parent edges are retained; extra graph edges play no role. -/
structure OrderedTreePresentation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : ℕ) where
  vertexEquiv : Fin (v + 1) ≃ V
  parents : OrderedParents v
  parent_adj : ∀ i : Fin v,
    G.Adj (vertexEquiv i.succ)
      (vertexEquiv (orderedParentIndex parents i))

/-- Every finite connected graph has an ordering in which each non-root
vertex is joined to an earlier vertex.  Ordering first by distance from a
root gives this directly, without making a choice of a pre-existing
spanning tree. -/
theorem connected_exists_orderedTreePresentation
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {v : ℕ} (hcard : Fintype.card V = v + 1) :
    Nonempty (OrderedTreePresentation G v) := by
  classical
  let root : V := Classical.choice hG.nonempty
  let q : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → ℕ ×ₗ Fin (Fintype.card V) :=
    fun x ↦ toLex (G.dist root x, q x)
  have hkey : Function.Injective key := by
    intro x y hxy
    apply q.injective
    exact congrArg (fun z ↦ (ofLex z).2) hxy
  letI : LinearOrder V := LinearOrder.lift' key hkey
  let e : Fin (v + 1) ≃o V := monoEquivOfFin V hcard
  have hroot_le : ∀ x : V, root ≤ x := by
    intro x
    by_cases hx : x = root
    · simp [hx]
    · apply le_of_lt
      change key root < key x
      have hpos : 0 < G.dist root x := hG.pos_dist_of_ne (Ne.symm hx)
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl (by simpa using hpos)
  have hroot_index : e.symm root = (0 : Fin (v + 1)) := by
    have hle : e.symm root ≤ e.symm (e 0) :=
      e.symm.monotone (hroot_le (e 0))
    apply le_antisymm
    · simpa using hle
    · exact Fin.zero_le _
  have hparent : ∀ i : Fin v, ∃ w : V,
      G.Adj (e i.succ) w ∧ e.symm w < i.succ := by
    intro i
    have hchild : e i.succ ≠ root := by
      intro heq
      have := congrArg e.symm heq
      simp only [e, OrderIso.symm_apply_apply, hroot_index] at this
      exact Fin.succ_ne_zero i this
    obtain ⟨p, hpPath, hpLen⟩ :=
      hG.exists_path_of_dist root (e i.succ)
    have hpNonNil : ¬p.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, hpLen]
      exact hG.pos_dist_of_ne (Ne.symm hchild)
    let w : V := p.penultimate
    have hadj : G.Adj (e i.succ) w := p.adj_penultimate hpNonNil |>.symm
    have hsub : p.dropLast.IsSubwalk p :=
      SimpleGraph.Walk.isSubwalk_take p (p.length - 1)
    have hdistw : G.dist root w = p.dropLast.length := by
      exact (SimpleGraph.length_eq_dist_of_subwalk hpLen hsub).symm
    have hdrop : p.dropLast.length + 1 = p.length := by
      rw [SimpleGraph.Walk.dropLast, SimpleGraph.Walk.take_length]
      have hpos : 0 < p.length :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mp hpNonNil
      omega
    have hdist_lt : G.dist root w < G.dist root (e i.succ) := by
      rw [hpLen.symm, hdistw]
      omega
    have hwlt : w < e i.succ := by
      change key w < key (e i.succ)
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl hdist_lt
    have hindexlt := e.symm.lt_iff_lt.mpr hwlt
    exact ⟨w, hadj, by simpa using hindexlt⟩
  choose parent hparent_adj hparent_lt using hparent
  let parents : OrderedParents v := fun i ↦
    ⟨(e.symm (parent i)).val, by
      have h := hparent_lt i
      exact h⟩
  refine ⟨{
    vertexEquiv := e.toEquiv
    parents := parents
    parent_adj := ?_ }⟩
  intro i
  have hindex : orderedParentIndex parents i = e.symm (parent i) := by
    apply Fin.ext
    rfl
  change G.Adj (e i.succ) (e (orderedParentIndex parents i))
  rw [hindex, e.apply_symm_apply]
  exact hparent_adj i

/-- Product of the edge kernels associated with an ordered rooted tree. -/
noncomputable def orderedTreeWeight {n v : ℕ} (p : OrderedParents v)
    (K : Fin v → Fin n → Fin n → ℝ) (x : Fin (v + 1) → Fin n) : ℝ :=
  ∏ i : Fin v, K i (x i.succ) (x (orderedParentIndex p i))

noncomputable def orderedTreeSum {n v : ℕ} (p : OrderedParents v)
    (K : Fin v → Fin n → Fin n → ℝ) : ℝ :=
  ∑ x : Fin (v + 1) → Fin n, orderedTreeWeight p K x

/-- Split a tuple into its restriction before the last coordinate and its
last coordinate. -/
def finFunctionInitLastEquiv (m n : ℕ) :
    (Fin (m + 1) → Fin n) ≃ (Fin m → Fin n) × Fin n where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last m))
  invFun x := Fin.lastCases x.2 x.1
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  right_inv x := by
    apply Prod.ext
    · funext i
      simp
    · simp

@[simp] theorem finFunctionInitLastEquiv_apply_fst {m n : ℕ}
    (x : Fin (m + 1) → Fin n) (i : Fin m) :
    (finFunctionInitLastEquiv m n x).1 i = x i.castSucc := rfl

@[simp] theorem finFunctionInitLastEquiv_apply_snd {m n : ℕ}
    (x : Fin (m + 1) → Fin n) :
    (finFunctionInitLastEquiv m n x).2 = x (Fin.last m) := rfl

@[simp] theorem finFunctionInitLastEquiv_symm_castSucc {m n : ℕ}
    (x : (Fin m → Fin n) × Fin n) (i : Fin m) :
    (finFunctionInitLastEquiv m n).symm x i.castSucc = x.1 i := by
  simp [finFunctionInitLastEquiv]

@[simp] theorem finFunctionInitLastEquiv_symm_last {m n : ℕ}
    (x : (Fin m → Fin n) × Fin n) :
    (finFunctionInitLastEquiv m n).symm x (Fin.last m) = x.2 := by
  simp [finFunctionInitLastEquiv]

theorem orderedParentIndex_castSucc {v : ℕ} (p : OrderedParents (v + 1))
    (i : Fin v) :
    orderedParentIndex p i.castSucc =
      Fin.castSucc (orderedParentIndex (fun j ↦ p j.castSucc) i) := by
  apply Fin.ext
  rfl

theorem orderedTreeWeight_succ_split {n v : ℕ}
    (p : OrderedParents (v + 1))
    (K : Fin (v + 1) → Fin n → Fin n → ℝ)
    (x : Fin (v + 2) → Fin n) :
    orderedTreeWeight p K x =
      orderedTreeWeight (fun i : Fin v ↦ p i.castSucc)
        (fun i : Fin v ↦ K i.castSucc)
        (fun i ↦ x i.castSucc) *
      K (Fin.last v) (x (Fin.last (v + 1)))
        (x (orderedParentIndex p (Fin.last v))) := by
  rw [orderedTreeWeight, Fin.prod_univ_castSucc]
  congr 1

theorem orderedTreeWeight_nonneg {n v : ℕ} (p : OrderedParents v)
    (K : Fin v → Fin n → Fin n → ℝ)
    (hK : ∀ i a b, 0 ≤ K i a b) (x : Fin (v + 1) → Fin n) :
    0 ≤ orderedTreeWeight p K x := by
  exact Finset.prod_nonneg fun i _ ↦ hK i _ _

/-- Leaf elimination for an ordered tree. -/
theorem orderedTreeSum_le {n v : ℕ} (p : OrderedParents v)
    (K : Fin v → Fin n → Fin n → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hK : ∀ i a b, 0 ≤ K i a b)
    (hline : ∀ i b, ∑ a, K i a b ≤ s) :
    orderedTreeSum p K ≤ (n : ℝ) * s ^ v := by
  induction v with
  | zero =>
      simp [orderedTreeSum, orderedTreeWeight]
  | succ v ih =>
      let p₀ : OrderedParents v := fun i ↦ p i.castSucc
      let K₀ : Fin v → Fin n → Fin n → ℝ := fun i ↦ K i.castSucc
      let e := finFunctionInitLastEquiv (v + 1) n
      let par : Fin (v + 1) :=
        p (Fin.last v)
      have hsum : orderedTreeSum p K =
          ∑ y : (Fin (v + 1) → Fin n) × Fin n,
            orderedTreeWeight p₀ K₀ y.1 *
              K (Fin.last v) y.2 (y.1 par) := by
        rw [orderedTreeSum]
        apply Fintype.sum_equiv e
        intro x
        rw [orderedTreeWeight_succ_split]
        simp only [e, finFunctionInitLastEquiv_apply_fst,
          finFunctionInitLastEquiv_apply_snd]
        congr 2
      rw [hsum, Fintype.sum_prod_type]
      calc
        (∑ y : Fin (v + 1) → Fin n,
            ∑ z : Fin n,
              orderedTreeWeight p₀ K₀ y *
                K (Fin.last v) z (y par)) =
            ∑ y : Fin (v + 1) → Fin n,
              orderedTreeWeight p₀ K₀ y *
                ∑ z : Fin n, K (Fin.last v) z (y par) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mul_sum]
        _ ≤ ∑ y : Fin (v + 1) → Fin n,
            orderedTreeWeight p₀ K₀ y * s := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left (hline (Fin.last v) (y par))
            (orderedTreeWeight_nonneg p₀ K₀
              (fun i a b ↦ hK i.castSucc a b) y)
        _ = orderedTreeSum p₀ K₀ * s := by
          rw [orderedTreeSum, Finset.sum_mul]
        _ ≤ ((n : ℝ) * s ^ v) * s := by
          exact mul_le_mul_of_nonneg_right
            (ih p₀ K₀ (fun i a b ↦ hK i.castSucc a b)
              (fun i b ↦ hline i.castSucc b)) hs
        _ = (n : ℝ) * s ^ (v + 1) := by rw [pow_succ]; ring

/-- A labelled incidence edge joins precisely the row and column blocks
containing that label. -/
def IncidenceLabelJoins {r : ℕ} (ρ σ : LabelPartition r) (l : Fin r)
    (u v : ↥ρ.parts ⊕ ↥σ.parts) : Prop :=
  (u = Sum.inl (partitionBlock ρ l) ∧
      v = Sum.inr (partitionBlock σ l)) ∨
    (u = Sum.inr (partitionBlock σ l) ∧
      v = Sum.inl (partitionBlock ρ l))

theorem partitionIncidenceGraph_adj_iff_exists_label {r : ℕ}
    (ρ σ : LabelPartition r) (u v : ↥ρ.parts ⊕ ↥σ.parts) :
    (partitionIncidenceGraph ρ σ).Adj u v ↔
      ∃ l : Fin r, IncidenceLabelJoins ρ σ l u v := by
  cases u with
  | inl A =>
      cases v with
      | inl A' => simp [partitionIncidenceGraph, IncidenceLabelJoins]
      | inr B =>
          constructor
          · rintro ⟨l, hlA, hlB⟩
            refine ⟨l, Or.inl ⟨?_, ?_⟩⟩
            · exact congrArg Sum.inl
                (partitionBlock_eq_of_mem ρ l A hlA).symm
            · exact congrArg Sum.inr
                (partitionBlock_eq_of_mem σ l B hlB).symm
          · rintro ⟨l, h⟩
            rcases h with h | h
            · have hA := Sum.inl_injective h.1
              have hB := Sum.inr_injective h.2
              subst A
              subst B
              exact ⟨l, partitionBlock_mem ρ l, partitionBlock_mem σ l⟩
            · simp at h

  | inr B =>
      cases v with
      | inl A =>
          constructor
          · rintro ⟨l, hlA, hlB⟩
            refine ⟨l, Or.inr ⟨?_, ?_⟩⟩
            · exact congrArg Sum.inr
                (partitionBlock_eq_of_mem σ l B hlB).symm
            · exact congrArg Sum.inl
                (partitionBlock_eq_of_mem ρ l A hlA).symm
          · rintro ⟨l, h⟩
            rcases h with h | h
            · simp at h
            · have hB := Sum.inr_injective h.1
              have hA := Sum.inl_injective h.2
              subst B
              subst A
              exact ⟨l, partitionBlock_mem ρ l, partitionBlock_mem σ l⟩
      | inr B' => simp [partitionIncidenceGraph, IncidenceLabelJoins]

/-- Distinct edges in an ordered parent tree receive distinct incidence
labels, even when the original incidence multigraph has parallel edges. -/
theorem OrderedTreePresentation.exists_injective_incidenceLabels
    {r v : ℕ} (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v) :
    ∃ label : Fin v → Fin r, Function.Injective label ∧
      ∀ i : Fin v,
        IncidenceLabelJoins ρ σ (label i)
          (P.vertexEquiv i.succ)
          (P.vertexEquiv (orderedParentIndex P.parents i)) := by
  classical
  have hex : ∀ i : Fin v, ∃ l : Fin r,
      IncidenceLabelJoins ρ σ l
        (P.vertexEquiv i.succ)
        (P.vertexEquiv (orderedParentIndex P.parents i)) := by
    intro i
    exact (partitionIncidenceGraph_adj_iff_exists_label ρ σ _ _).mp
      (P.parent_adj i)
  choose label hlabel using hex
  refine ⟨label, ?_, hlabel⟩
  intro i j hij
  have hi := hlabel i
  have hj := hlabel j
  rw [hij] at hi
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · have hc : P.vertexEquiv i.succ = P.vertexEquiv j.succ :=
      hi.1.trans hj.1.symm
    apply Fin.ext
    have hc' := congrArg Fin.val (P.vertexEquiv.injective hc)
    simpa using hc'
  · have hcpar : i.succ = orderedParentIndex P.parents j := by
      apply P.vertexEquiv.injective
      exact hi.1.trans hj.2.symm
    have hparc : orderedParentIndex P.parents i = j.succ := by
      apply P.vertexEquiv.injective
      exact hi.2.trans hj.1.symm
    have hpi : (orderedParentIndex P.parents i).val < i.succ.val := by
      exact (P.parents i).isLt
    have hpj : (orderedParentIndex P.parents j).val < j.succ.val := by
      exact (P.parents j).isLt
    have hcpar' := congrArg Fin.val hcpar
    have hparc' := congrArg Fin.val hparc
    omega
  · have hcpar : i.succ = orderedParentIndex P.parents j := by
      apply P.vertexEquiv.injective
      exact hi.1.trans hj.2.symm
    have hparc : orderedParentIndex P.parents i = j.succ := by
      apply P.vertexEquiv.injective
      exact hi.2.trans hj.1.symm
    have hpi : (orderedParentIndex P.parents i).val < i.succ.val := by
      exact (P.parents i).isLt
    have hpj : (orderedParentIndex P.parents j).val < j.succ.val := by
      exact (P.parents j).isLt
    have hcpar' := congrArg Fin.val hcpar
    have hparc' := congrArg Fin.val hparc
    omega
  · have hc : P.vertexEquiv i.succ = P.vertexEquiv j.succ :=
      hi.1.trans hj.1.symm
    apply Fin.ext
    have hc' := congrArg Fin.val (P.vertexEquiv.injective hc)
    simpa using hc'

noncomputable def incidenceTreeKernel {n r v : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v)
    (i : Fin v) (a b : Fin n) : ℝ :=
  match P.vertexEquiv i.succ with
  | Sum.inl _ => |E a b|
  | Sum.inr _ => |E b a|

theorem incidenceTreeKernel_nonneg {n r v : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v) :
    ∀ i a b, 0 ≤ incidenceTreeKernel E ρ σ P i a b := by
  intro i a b
  simp only [incidenceTreeKernel]
  split <;> positivity

theorem incidenceTreeKernel_line_le {n r v : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hE : SmallLineNormConditions E s C₀)
    (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v) :
    ∀ i b, ∑ a, incidenceTreeKernel E ρ σ P i a b ≤ s := by
  intro i b
  simp only [incidenceTreeKernel]
  split
  · exact hE.column_l1_le b
  · exact hE.row_l1_le b

noncomputable def partitionAbsFactor {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r)
    (x : (↥ρ.parts ⊕ ↥σ.parts) → Fin n) (l : Fin r) : ℝ :=
  |E (x (Sum.inl (partitionBlock ρ l)))
      (x (Sum.inr (partitionBlock σ l)))|

theorem partitionAbsFactor_treeLabel {n r v : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v)
    (label : Fin v → Fin r)
    (hlabel : ∀ i : Fin v,
      IncidenceLabelJoins ρ σ (label i)
        (P.vertexEquiv i.succ)
        (P.vertexEquiv (orderedParentIndex P.parents i)))
    (x : Fin (v + 1) → Fin n) (i : Fin v) :
    partitionAbsFactor E ρ σ
        ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) (label i) =
      incidenceTreeKernel E ρ σ P i (x i.succ)
        (x (orderedParentIndex P.parents i)) := by
  rcases hlabel i with h | h
  · rcases h with ⟨hchild, hparent⟩
    have hchild_inv :
        P.vertexEquiv.symm (Sum.inl (partitionBlock ρ (label i))) = i.succ := by
      rw [← hchild, P.vertexEquiv.symm_apply_apply]
    simp only [partitionAbsFactor, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.refl_apply]
    rw [← hchild, ← hparent]
    simp [incidenceTreeKernel, hchild, hchild_inv]
  · rcases h with ⟨hchild, hparent⟩
    have hchild_inv :
        P.vertexEquiv.symm (Sum.inr (partitionBlock σ (label i))) = i.succ := by
      rw [← hchild, P.vertexEquiv.symm_apply_apply]
    simp only [partitionAbsFactor, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.refl_apply]
    rw [← hparent, ← hchild]
    simp [incidenceTreeKernel, hchild, hchild_inv]

/-- The spanning-tree contraction estimate before replacing the number of
tree edges by the partition block count. -/
theorem abs_partitionContraction_le_of_orderedTreePresentation
    {n r v : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hE : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (ρ σ : LabelPartition r)
    (P : OrderedTreePresentation (partitionIncidenceGraph ρ σ) v) :
    |partitionContraction E ρ σ| ≤
      (n : ℝ) * s ^ v * C₀ ^ (r - v) := by
  classical
  obtain ⟨label, hlabel_inj, hlabel⟩ :=
    P.exists_injective_incidenceLabels ρ σ
  let treeLabels : Finset (Fin r) := Finset.univ.image label
  have htree_card : treeLabels.card = v := by
    simp only [treeLabels]
    rw [Finset.card_image_of_injective Finset.univ hlabel_inj]
    simp
  have hvle : v ≤ r := by
    rw [← htree_card]
    calc
      treeLabels.card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card (by simp [treeLabels])
      _ = r := by simp
  have habssum : |partitionContraction E ρ σ| ≤
      ∑ α : ↥ρ.parts → Fin n,
        ∑ β : ↥σ.parts → Fin n,
          ∏ l : Fin r, |E (α (partitionBlock ρ l))
            (β (partitionBlock σ l))| := by
    rw [partitionContraction]
    calc
      |∑ α : ↥ρ.parts → Fin n,
          ∑ β : ↥σ.parts → Fin n,
            ∏ l : Fin r,
              E (α (partitionBlock ρ l))
                (β (partitionBlock σ l))| ≤
          ∑ α : ↥ρ.parts → Fin n,
            |∑ β : ↥σ.parts → Fin n,
              ∏ l : Fin r,
                E (α (partitionBlock ρ l))
                  (β (partitionBlock σ l))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : ↥ρ.parts → Fin n,
          ∑ β : ↥σ.parts → Fin n,
            |∏ l : Fin r,
              E (α (partitionBlock ρ l))
                (β (partitionBlock σ l))| := by
        apply Finset.sum_le_sum
        intro α hα
        exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro α hα
        apply Finset.sum_congr rfl
        intro β hβ
        rw [Finset.abs_prod]
  have hsum_vertices :
      (∑ α : ↥ρ.parts → Fin n,
        ∑ β : ↥σ.parts → Fin n,
          ∏ l : Fin r, |E (α (partitionBlock ρ l))
            (β (partitionBlock σ l))|) =
      ∑ x : (↥ρ.parts ⊕ ↥σ.parts) → Fin n,
        ∏ l : Fin r, partitionAbsFactor E ρ σ x l := by
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv
      (Equiv.sumArrowEquivProdArrow ↥ρ.parts ↥σ.parts (Fin n))
    intro x
    simp [partitionAbsFactor]
  have hsum_ordered :
      (∑ x : (↥ρ.parts ⊕ ↥σ.parts) → Fin n,
        ∏ l : Fin r, partitionAbsFactor E ρ σ x l) =
      ∑ x : Fin (v + 1) → Fin n,
        ∏ l : Fin r, partitionAbsFactor E ρ σ
          ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) l := by
    symm
    apply Fintype.sum_equiv
      (P.vertexEquiv.arrowCongr (Equiv.refl (Fin n)))
    intro x
    rfl
  have hpoint : ∀ x : Fin (v + 1) → Fin n,
      (∏ l : Fin r, partitionAbsFactor E ρ σ
          ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) l) ≤
        C₀ ^ (r - v) * orderedTreeWeight P.parents
          (incidenceTreeKernel E ρ σ P) x := by
    intro x
    let f : Fin r → ℝ := fun l ↦ partitionAbsFactor E ρ σ
      ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) l
    have hf_nonneg : ∀ l, 0 ≤ f l := by
      intro l
      exact abs_nonneg _
    have hsplit : (∏ l : Fin r, f l) =
        (∏ l ∈ (Finset.univ : Finset (Fin r)) \ treeLabels, f l) *
          ∏ l ∈ treeLabels, f l := by
      exact (Finset.prod_sdiff (by simp : treeLabels ⊆
        (Finset.univ : Finset (Fin r)))).symm
    have hcomp : (∏ l ∈ (Finset.univ : Finset (Fin r)) \ treeLabels, f l) ≤
        C₀ ^ (r - v) := by
      calc
        (∏ l ∈ (Finset.univ : Finset (Fin r)) \ treeLabels, f l) ≤
            ∏ _l ∈ (Finset.univ : Finset (Fin r)) \ treeLabels, C₀ := by
          apply Finset.prod_le_prod
          · intro l hl
            exact hf_nonneg l
          · intro l hl
            exact hE.entry_abs_le _ _
        _ = C₀ ^ (r - v) := by
          rw [Finset.prod_const, Finset.card_sdiff]
          · simp [htree_card]
    have htree : (∏ l ∈ treeLabels, f l) =
        orderedTreeWeight P.parents (incidenceTreeKernel E ρ σ P) x := by
      rw [orderedTreeWeight]
      calc
        (∏ l ∈ treeLabels, f l) = ∏ l : ↥treeLabels, f l.1 := by
          exact (Finset.prod_attach treeLabels f).symm
        _ = ∏ i : Fin v, f (label i) := by
          let elabel : Fin v ≃ ↥treeLabels := Equiv.ofBijective
            (fun i : Fin v ↦
              (⟨label i, by simp [treeLabels]⟩ : ↥treeLabels)) (by
                constructor
                · intro i j hij
                  exact hlabel_inj (congrArg Subtype.val hij)
                · intro l
                  obtain ⟨i, hiuniv, hi⟩ := Finset.mem_image.mp l.2
                  exact ⟨i, Subtype.ext hi⟩)
          symm
          apply Fintype.prod_equiv elabel
          intro i
          rfl
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i hi
          exact partitionAbsFactor_treeLabel E ρ σ P label hlabel x i
    rw [show (∏ l : Fin r, partitionAbsFactor E ρ σ
      ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) l) =
        ∏ l : Fin r, f l by rfl, hsplit, htree]
    exact mul_le_mul_of_nonneg_right hcomp
      (orderedTreeWeight_nonneg P.parents
        (incidenceTreeKernel E ρ σ P)
        (incidenceTreeKernel_nonneg E ρ σ P) x)
  calc
    |partitionContraction E ρ σ| ≤
        ∑ α : ↥ρ.parts → Fin n,
          ∑ β : ↥σ.parts → Fin n,
            ∏ l : Fin r, |E (α (partitionBlock ρ l))
              (β (partitionBlock σ l))| := habssum
    _ = ∑ x : Fin (v + 1) → Fin n,
        ∏ l : Fin r, partitionAbsFactor E ρ σ
          ((P.vertexEquiv.arrowCongr (Equiv.refl (Fin n))) x) l := by
      rw [hsum_vertices, hsum_ordered]
    _ ≤ ∑ x : Fin (v + 1) → Fin n,
        C₀ ^ (r - v) * orderedTreeWeight P.parents
          (incidenceTreeKernel E ρ σ P) x := by
      exact Finset.sum_le_sum fun x _ ↦ hpoint x
    _ = C₀ ^ (r - v) * orderedTreeSum P.parents
        (incidenceTreeKernel E ρ σ P) := by
      rw [orderedTreeSum, Finset.mul_sum]
    _ ≤ C₀ ^ (r - v) * ((n : ℝ) * s ^ v) := by
      exact mul_le_mul_of_nonneg_left
        (orderedTreeSum_le P.parents (incidenceTreeKernel E ρ σ P)
          hs (incidenceTreeKernel_nonneg E ρ σ P)
          (incidenceTreeKernel_line_le hE ρ σ P)) (pow_nonneg hC₀ _)
    _ = (n : ℝ) * s ^ v * C₀ ^ (r - v) := by ring

/-- Lemma 2.7 of the paper: a connected contraction is bounded by a
spanning-tree factor and one entry bound for every complementary labelled
edge. -/
theorem abs_partitionContraction_le {n r : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hE : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (ρ σ : LabelPartition r) (hconn : PartitionPairConnected ρ σ)
    (hρ : NoSingletonBlocks ρ) (hσ : NoSingletonBlocks σ) :
    |partitionContraction E ρ σ| ≤
      (n : ℝ) *
        s ^ (Fintype.card ↥ρ.parts + Fintype.card ↥σ.parts - 1) *
        C₀ ^ (incidenceExcess ρ σ + 1) := by
  let V := ↥ρ.parts ⊕ ↥σ.parts
  let v := Fintype.card V - 1
  have hVpos : 0 < Fintype.card V := by
    exact Fintype.card_pos_iff.mpr hconn.nonempty
  have hcard : Fintype.card V = v + 1 := by
    simp only [v]
    omega
  obtain ⟨P⟩ :=
    connected_exists_orderedTreePresentation hconn hcard
  have hbase := abs_partitionContraction_le_of_orderedTreePresentation
    hE hs hC₀ ρ σ P
  have hVcard : Fintype.card V =
      Fintype.card ↥ρ.parts + Fintype.card ↥σ.parts := by
    simp [V]
  have hvertices : v =
      Fintype.card ↥ρ.parts + Fintype.card ↥σ.parts - 1 := by
    rw [← hVcard]
  have hle := card_parts_add_card_parts_le ρ σ hρ hσ
  have hexponent : r - v = incidenceExcess ρ σ + 1 := by
    rw [hvertices, incidenceExcess]
    omega
  rw [hexponent] at hbase
  rw [hvertices] at hbase
  exact hbase

end LatinRectangles
