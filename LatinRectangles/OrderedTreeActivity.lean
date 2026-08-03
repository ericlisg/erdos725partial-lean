import LatinRectangles.TreeContraction
import LatinRectangles.RootedTreeCode

/-!
# Weighted sums along ordered rooted trees

This is the polymer analogue of `orderedTreeSum_le`: the root carries its
own activity, so the factor `|V|` is replaced by the exact total activity
`W`.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Generic version of splitting a finite tuple into its initial coordinates
and its last coordinate. -/
def finFunctionInitLastEquivGeneric (m : ℕ) (α : Type*) :
    (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last m))
  invFun x := Fin.lastCases x.2 x.1
  left_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv x := by
    apply Prod.ext
    · funext i
      simp
    · simp

@[simp] theorem finFunctionInitLastEquivGeneric_apply_fst {m : ℕ}
    {α : Type*} (x : Fin (m + 1) → α) (i : Fin m) :
    (finFunctionInitLastEquivGeneric m α x).1 i = x i.castSucc := rfl

@[simp] theorem finFunctionInitLastEquivGeneric_apply_snd {m : ℕ}
    {α : Type*} (x : Fin (m + 1) → α) :
    (finFunctionInitLastEquivGeneric m α x).2 = x (Fin.last m) := rfl

@[simp] theorem finFunctionInitLastEquivGeneric_symm_castSucc {m : ℕ}
    {α : Type*} (x : (Fin m → α) × α) (i : Fin m) :
    (finFunctionInitLastEquivGeneric m α).symm x i.castSucc = x.1 i := by
  simp [finFunctionInitLastEquivGeneric]

@[simp] theorem finFunctionInitLastEquivGeneric_symm_last {m : ℕ}
    {α : Type*} (x : (Fin m → α) × α) :
    (finFunctionInitLastEquivGeneric m α).symm x (Fin.last m) = x.2 := by
  simp [finFunctionInitLastEquivGeneric]

/-- Root activity times the product of child-to-parent kernels. -/
noncomputable def orderedWeightedTreeWeight {α : Type*} {v : ℕ}
    (p : OrderedParents v) (a : α → ℝ)
    (K : Fin v → α → α → ℝ) (x : Fin (v + 1) → α) : ℝ :=
  a (x 0) * ∏ i : Fin v, K i (x i.succ) (x (orderedParentIndex p i))

noncomputable def orderedWeightedTreeSum {α : Type*} [Fintype α] {v : ℕ}
    (p : OrderedParents v) (a : α → ℝ)
    (K : Fin v → α → α → ℝ) : ℝ :=
  ∑ x : Fin (v + 1) → α, orderedWeightedTreeWeight p a K x

theorem orderedWeightedTreeWeight_succ_split {α : Type*} {v : ℕ}
    (p : OrderedParents (v + 1)) (a : α → ℝ)
    (K : Fin (v + 1) → α → α → ℝ)
    (x : Fin (v + 2) → α) :
    orderedWeightedTreeWeight p a K x =
      orderedWeightedTreeWeight (fun i : Fin v ↦ p i.castSucc) a
        (fun i : Fin v ↦ K i.castSucc) (fun i ↦ x i.castSucc) *
      K (Fin.last v) (x (Fin.last (v + 1)))
        (x (orderedParentIndex p (Fin.last v))) := by
  rw [orderedWeightedTreeWeight, orderedWeightedTreeWeight,
    Fin.prod_univ_castSucc]
  have hprod :
      (∏ i : Fin v,
        K i.castSucc (x i.castSucc.succ)
          (x (orderedParentIndex p i.castSucc))) =
      ∏ i : Fin v,
        K i.castSucc (x i.succ.castSucc)
          (x (orderedParentIndex (fun j ↦ p j.castSucc) i).castSucc) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [orderedParentIndex_castSucc]
    rfl
  rw [hprod]
  have hzero : (0 : Fin (v + 2)) = Fin.castSucc (0 : Fin (v + 1)) := by
    apply Fin.ext
    rfl
  have hlast : (Fin.last v).succ = Fin.last (v + 1) := by
    apply Fin.ext
    rfl
  rw [hzero, hlast]
  ring

theorem orderedWeightedTreeWeight_nonneg {α : Type*} {v : ℕ}
    (p : OrderedParents v) (a : α → ℝ)
    (K : Fin v → α → α → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hK : ∀ i x y, 0 ≤ K i x y) (z : Fin (v + 1) → α) :
    0 ≤ orderedWeightedTreeWeight p a K z := by
  exact mul_nonneg (ha _) (Finset.prod_nonneg fun i hi ↦ hK i _ _)

/-- Generic leaf elimination with an activity-weighted root. -/
theorem orderedWeightedTreeSum_le {α : Type*} [Fintype α] {v : ℕ}
    (p : OrderedParents v) (a : α → ℝ)
    (K : Fin v → α → α → ℝ) {W Δ : ℝ}
    (ha : ∀ x, 0 ≤ a x) (hK : ∀ i x y, 0 ≤ K i x y)
    (hW : ∑ x, a x ≤ W) (hΔ : ∀ i y, ∑ x, K i x y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) :
    orderedWeightedTreeSum p a K ≤ W * Δ ^ v := by
  induction v with
  | zero =>
      rw [orderedWeightedTreeSum]
      calc
        (∑ x : Fin 1 → α, orderedWeightedTreeWeight p a K x) =
            ∑ z : α, a z := by
          apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) α)
          intro x
          simp [orderedWeightedTreeWeight]
        _ ≤ W := hW
        _ = W * Δ ^ 0 := by ring
  | succ v ih =>
      let p₀ : OrderedParents v := fun i ↦ p i.castSucc
      let K₀ : Fin v → α → α → ℝ := fun i ↦ K i.castSucc
      let e := finFunctionInitLastEquivGeneric (v + 1) α
      let par : Fin (v + 1) := p (Fin.last v)
      have hsum : orderedWeightedTreeSum p a K =
          ∑ y : (Fin (v + 1) → α) × α,
            orderedWeightedTreeWeight p₀ a K₀ y.1 *
              K (Fin.last v) y.2 (y.1 par) := by
        rw [orderedWeightedTreeSum]
        apply Fintype.sum_equiv e
        intro x
        rw [orderedWeightedTreeWeight_succ_split]
        simp only [e, finFunctionInitLastEquivGeneric_apply_fst,
          finFunctionInitLastEquivGeneric_apply_snd]
        congr 2
      rw [hsum, Fintype.sum_prod_type]
      calc
        (∑ y : Fin (v + 1) → α,
            ∑ z : α, orderedWeightedTreeWeight p₀ a K₀ y *
              K (Fin.last v) z (y par)) =
            ∑ y : Fin (v + 1) → α,
              orderedWeightedTreeWeight p₀ a K₀ y *
                ∑ z : α, K (Fin.last v) z (y par) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mul_sum]
        _ ≤ ∑ y : Fin (v + 1) → α,
            orderedWeightedTreeWeight p₀ a K₀ y * Δ := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left (hΔ (Fin.last v) (y par))
            (orderedWeightedTreeWeight_nonneg p₀ a K₀ ha
              (fun i x y ↦ hK i.castSucc x y) y)
        _ = orderedWeightedTreeSum p₀ a K₀ * Δ := by
          rw [orderedWeightedTreeSum, Finset.sum_mul]
        _ ≤ (W * Δ ^ v) * Δ := by
          exact mul_le_mul_of_nonneg_right
            (ih p₀ K₀ (fun i x y ↦ hK i.castSucc x y)
              (fun i y ↦ hΔ i.castSucc y)) hΔ0
        _ = W * Δ ^ (v + 1) := by rw [pow_succ]; ring

/-- The graph of pairs of coordinates satisfying a symmetric relation. -/
def tupleRelationGraph {α V : Type*} (R : α → α → Prop)
    (hR : Symmetric R) (x : V → α) : SimpleGraph V where
  Adj i j := i ≠ j ∧ R (x i) (x j)
  symm := fun _ _ h ↦ ⟨h.1.symm, hR h.2⟩
  loopless := fun _ h ↦ h.1 rfl

@[simp] theorem tupleRelationGraph_adj {α V : Type*} (R : α → α → Prop)
    (hR : Symmetric R) (x : V → α) (i j : V) :
    (tupleRelationGraph R hR x).Adj i j ↔ i ≠ j ∧ R (x i) (x j) :=
  Iff.rfl

/-- Activity of a tuple when all edges of `T` satisfy `R`, and zero
otherwise.  Packaging the classical proposition test in a definition keeps
later theorem statements free of decidability parameters. -/
noncomputable def compatibleTupleActivity {α : Type*} {r : ℕ}
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (T : SimpleGraph (Fin r)) (x : Fin r → α) : ℝ := by
  classical
  exact if T ≤ tupleRelationGraph R hR x then ∏ i, a (x i) else 0

/-- Total activity in the `R`-neighbourhood of `y`. -/
noncomputable def relationNeighbourActivity {α : Type*}
    [Fintype α] (R : α → α → Prop) (a : α → ℝ) (y : α) : ℝ := by
  classical
  exact ∑ x, if R x y then a x else 0

/-- A fixed connected incompatibility graph costs one total activity at the
root and one neighbourhood activity for every other vertex.  The proof
selects the ordered spanning tree supplied by
`connected_exists_orderedTreePresentation` and eliminates its leaves. -/
theorem fixedConnectedGraphActivity_le {α : Type*} [Fintype α]
    {r : ℕ} (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (T : SimpleGraph (Fin r)) (hT : T.Connected) {W Δ : ℝ}
    (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r) :
    (∑ x : Fin r → α, compatibleTupleActivity R hR a T x) ≤
      W * Δ ^ (r - 1) := by
  classical
  let v := r - 1
  have hrv : r = v + 1 := by
    dsimp [v]
    omega
  let P : OrderedTreePresentation T v :=
    Classical.choice (connected_exists_orderedTreePresentation hT (by
      simpa using hrv))
  let e := P.vertexEquiv.arrowCongr (Equiv.refl α)
  let K : Fin v → α → α → ℝ :=
    fun _ child parent ↦ if R child parent then a child else 0
  have hK0 : ∀ i child parent, 0 ≤ K i child parent := by
    intro i child parent
    dsimp [K]
    split
    · exact ha _
    · exact le_rfl
  have hKsum : ∀ i parent, ∑ child, K i child parent ≤ Δ := by
    intro i parent
    simpa only [K, relationNeighbourActivity] using hΔ parent
  have hpoint : ∀ y : Fin (v + 1) → α,
      compatibleTupleActivity R hR a T (e y) ≤
        orderedWeightedTreeWeight P.parents a K y := by
    intro y
    rw [compatibleTupleActivity]
    split_ifs with hcompat
    · have hparent : ∀ i : Fin v,
          R (y i.succ) (y (orderedParentIndex P.parents i)) := by
        intro i
        have hadj := hcompat (P.parent_adj i)
        have hrel := (tupleRelationGraph_adj R hR (e y)
          (P.vertexEquiv i.succ)
          (P.vertexEquiv (orderedParentIndex P.parents i))).mp hadj |>.2
        simpa only [e, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, P.vertexEquiv.symm_apply_apply] using hrel
      have hprod : (∏ i : Fin r, a ((e y) i)) =
          ∏ i : Fin (v + 1), a (y i) := by
        apply Fintype.prod_equiv P.vertexEquiv.symm
        intro i
        rfl
      rw [hprod, Fin.prod_univ_succ]
      simp only [orderedWeightedTreeWeight, K, hparent, ↓reduceIte]
      exact le_rfl
    · exact orderedWeightedTreeWeight_nonneg P.parents a K ha hK0 y
  calc
    (∑ x : Fin r → α, compatibleTupleActivity R hR a T x) =
        ∑ y : Fin (v + 1) → α,
          compatibleTupleActivity R hR a T (e y) := by
      symm
      apply Fintype.sum_equiv e
      intro y
      rfl
    _ ≤ ∑ y : Fin (v + 1) → α,
        orderedWeightedTreeWeight P.parents a K y :=
      Finset.sum_le_sum fun y _ ↦ hpoint y
    _ = orderedWeightedTreeSum P.parents a K := rfl
    _ ≤ W * Δ ^ v :=
      orderedWeightedTreeSum_le P.parents a K ha hK0 hW hKsum hΔ0
    _ = W * Δ ^ (r - 1) := by rfl

end LatinRectangles
