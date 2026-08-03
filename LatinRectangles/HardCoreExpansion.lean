import LatinRectangles.GraphExponential
import LatinRectangles.ClusterBounds
import LatinRectangles.PartialPermutation

/-!
# Exact hard-core exponential expansion

The finite graph exponential formula is applied to ordered polymer tuples.
The resulting moment--cumulant identity is then promoted to the analytic
cluster identity under the explicit absolute-convergence hypotheses.
-/

open scoped BigOperators

namespace LatinRectangles

variable {α : Type*} [Fintype α]

noncomputable local instance hardCoreSimpleGraphDecidableEq
    {V : Type*} [Fintype V] [DecidableEq V] : DecidableEq (SimpleGraph V) :=
  Classical.decEq _

/-- The signed connected activity on an arbitrary finite label type. -/
noncomputable def connectedActivityOnType
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) : ℝ :=
  ∑ x : V → α,
    (((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)) *
      ∏ i, a (x i)

/-- Canonical signed connected activity on `r` ordered labels. -/
noncomputable def connectedActivity
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) : ℝ :=
  connectedActivityOnType (V := Fin r) R hR a

/-- Ordered hard-core moment: the activity of a tuple is retained exactly
when its incompatibility graph has no edges. -/
noncomputable def hardCoreMoment
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) : ℝ :=
  by
    classical
    exact ∑ x : Fin r → α,
      if tupleRelationGraph R hR x = ⊥ then ∏ i, a (x i) else 0

/-- The block of a partition of an arbitrary finite type containing `v`. -/
def typePartitionBlock {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (v : V) : ↑P.parts :=
  ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩

theorem typePartitionBlock_mem {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (v : V) :
    v ∈ (typePartitionBlock P v).1 :=
  P.mem_part (Finset.mem_univ v)

theorem typePartitionBlock_eq_of_mem
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (v : V) (B : ↑P.parts) (hv : v ∈ B.1) :
    typePartitionBlock P v = B := by
  apply Subtype.ext
  exact P.part_eq_of_mem B.2 hv

/-- Restrict a function independently to every block of a partition. -/
noncomputable def partitionFunctionEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) :
    (V → α) ≃ ((B : ↑P.parts) → (↑(B.1 : Set V) → α)) where
  toFun x B i := x i.1
  invFun y v := y (typePartitionBlock P v) ⟨v, typePartitionBlock_mem P v⟩
  left_inv x := by
    funext v
    rfl
  right_inv y := by
    funext B i
    change y (typePartitionBlock P i.1)
      ⟨i.1, typePartitionBlock_mem P i.1⟩ = y B i
    let z₁ : Σ C : ↑P.parts, ↑(C.1 : Set V) :=
      ⟨typePartitionBlock P i.1,
        ⟨i.1, typePartitionBlock_mem P i.1⟩⟩
    let z₂ : Σ C : ↑P.parts, ↑(C.1 : Set V) := ⟨B, i⟩
    change (fun z : Σ C : ↑P.parts, ↑(C.1 : Set V) ↦ y z.1 z.2) z₁ =
      (fun z : Σ C : ↑P.parts, ↑(C.1 : Set V) ↦ y z.1 z.2) z₂
    apply congrArg (fun z : Σ C : ↑P.parts, ↑(C.1 : Set V) ↦ y z.1 z.2)
    apply P.equivSigmaParts.symm.injective
    apply Subtype.ext
    rfl

omit [Fintype α] in
@[simp] theorem partitionFunctionEquiv_apply
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (x : V → α) (B : ↑P.parts)
    (i : ↑(B.1 : Set V)) :
    partitionFunctionEquiv P x B i = x i.1 := rfl

omit [Fintype α] in
theorem induce_tupleRelationGraph_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (x : V → α)
    (B : Finset V) :
    (tupleRelationGraph R hR x).induce (B : Set V) =
      tupleRelationGraph R hR (fun i : ↑(B : Set V) ↦ x i.1) := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [SimpleGraph.induce_adj, tupleRelationGraph_adj]
  exact and_congr (Subtype.val_injective.ne_iff) Iff.rfl

omit [Fintype α] in
theorem tupleRelationGraph_arrowCongr
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (R : α → α → Prop) (hR : Symmetric R) (e : V ≃ W)
    (x : V → α) :
    tupleRelationGraph R hR
        ((e.arrowCongr (Equiv.refl α)) x) =
      e.simpleGraph (tupleRelationGraph R hR x) := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  simp only [tupleRelationGraph_adj, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.refl_apply, Equiv.simpleGraph_apply,
    SimpleGraph.comap_adj]
  exact and_congr e.symm.injective.ne_iff.symm Iff.rfl

theorem connectedActivityOnType_eq_of_equiv
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (e : V ≃ W) :
    connectedActivityOnType (V := V) R hR a =
      connectedActivityOnType (V := W) R hR a := by
  classical
  let ex : (V → α) ≃ (W → α) := e.arrowCongr (Equiv.refl α)
  unfold connectedActivityOnType
  apply Fintype.sum_equiv ex
  intro x
  have hgraph := tupleRelationGraph_arrowCongr R hR e x
  have hursell : ursellCoefficient
      (tupleRelationGraph R hR (ex x)) =
      ursellCoefficient (tupleRelationGraph R hR x) := by
    rw [hgraph]
    exact ursellCoefficient_simpleGraph e (tupleRelationGraph R hR x)
  rw [hursell]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [ex, Equiv.arrowCongr_apply]

theorem connectedActivityOnType_eq_connectedActivity_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) :
    connectedActivityOnType (V := V) R hR a =
      connectedActivity R hR a (Fintype.card V) := by
  exact connectedActivityOnType_eq_of_equiv R hR a (Fintype.equivFin V)

theorem graphBotIndicator_eq_partition_product
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    (if H = ⊥ then (1 : ℤ) else 0) =
      ∑ P : TypePartition V,
        ∏ B : ↑P.parts, ursellCoefficient (H.induce (B.1 : Set V)) := by
  classical
  calc
    (if H = ⊥ then (1 : ℤ) else 0) = subgraphAlternatingSum H :=
      (subgraphAlternatingSum_eq_ite H).symm
    _ = _ := subgraphAlternatingSum_eq_partition_product H

/-- A product over all vertices factors into products over the blocks of a
partition. -/
theorem prod_eq_prod_parts
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : TypePartition V) (f : V → ℝ) :
    (∏ v : V, f v) =
      ∏ B : ↑P.parts, ∏ i : ↑(B.1 : Set V), f i.1 := by
  let e : V ≃ (Σ B : ↑P.parts, ↑(B.1 : Set V)) :=
    (Equiv.subtypeUnivEquiv (fun v : V ↦ Finset.mem_univ v)).symm.trans
      P.equivSigmaParts
  calc
    (∏ v : V, f v) =
        ∏ z : (Σ B : ↑P.parts, ↑(B.1 : Set V)), f (e.symm z) := by
      apply Fintype.prod_equiv e
      intro v
      rfl
    _ = ∏ B : ↑P.parts, ∏ i : ↑(B.1 : Set V), f i.1 := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro B hB
      apply Finset.prod_congr rfl
      intro i hi
      change f i.1 = f i.1
      rfl

/-- One block's contribution in the pointwise graph decomposition. -/
noncomputable def tuplePartitionBlockTerm
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (x : V → α) (P : TypePartition V) (B : ↑P.parts) : ℝ :=
  (((ursellCoefficient
      ((tupleRelationGraph R hR x).induce (B.1 : Set V)) : ℤ) : ℝ)) *
    ∏ i : ↑(B.1 : Set V), a (x i.1)

omit [Fintype α] in
/-- Pointwise connected-component decomposition of the compatibility
indicator, including the tuple activity. -/
theorem hardCoreTupleTerm_eq_partition_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (x : V → α) :
    (if tupleRelationGraph R hR x = ⊥ then ∏ i, a (x i) else 0) =
      ∑ P : TypePartition V,
        ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B := by
  classical
  let H := tupleRelationGraph R hR x
  let A : ℝ := ∏ i, a (x i)
  have hint := graphBotIndicator_eq_partition_product H
  have hreal := congrArg (fun z : ℤ ↦ (z : ℝ)) hint
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_sum, Int.cast_prod] at hreal
  calc
    (if H = ⊥ then ∏ i, a (x i) else 0) =
        (if H = ⊥ then (1 : ℝ) else 0) * A := by
      split_ifs <;> simp [A]
    _ = (∑ P : TypePartition V,
          ∏ B : ↑P.parts,
            ((ursellCoefficient (H.induce (B.1 : Set V)) : ℤ) : ℝ)) * A := by
      rw [hreal]
    _ = ∑ P : TypePartition V,
        ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro P hP
      dsimp only [A]
      rw [prod_eq_prod_parts P (fun i ↦ a (x i)), ← Finset.prod_mul_distrib]
      rfl

theorem hardCoreMoment_eq_partition_block_sum
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) :
    hardCoreMoment R hR a r =
      ∑ P : TypePartition (Fin r),
        ∑ x : Fin r → α,
          ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B := by
  classical
  rw [hardCoreMoment]
  calc
    (∑ x : Fin r → α,
        if tupleRelationGraph R hR x = ⊥ then ∏ i, a (x i) else 0) =
        ∑ x : Fin r → α, ∑ P : TypePartition (Fin r),
          ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hardCoreTupleTerm_eq_partition_sum R hR a x
    _ = _ := Finset.sum_comm

/-- Once a partition is fixed, summing the tuple labels factors exactly
into one independent connected activity for each block. -/
theorem sum_tuplePartitionBlockTerm_eq_prod_connectedActivityOnType
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (P : TypePartition V) :
    (∑ x : V → α,
        ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B) =
      ∏ B : ↑P.parts,
        connectedActivityOnType (V := ↑(B.1 : Set V)) R hR a := by
  classical
  let ex := partitionFunctionEquiv (α := α) P
  calc
    (∑ x : V → α,
        ∏ B : ↑P.parts, tuplePartitionBlockTerm R hR a x P B) =
      ∑ y : ((B : ↑P.parts) → (↑(B.1 : Set V) → α)),
        ∏ B : ↑P.parts,
          (((ursellCoefficient (tupleRelationGraph R hR (y B)) : ℤ) : ℝ)) *
            ∏ i : ↑(B.1 : Set V), a (y B i) := by
      apply Fintype.sum_equiv ex
      intro x
      apply Finset.prod_congr rfl
      intro B hB
      unfold tuplePartitionBlockTerm
      rw [induce_tupleRelationGraph_eq]
      rfl
    _ = _ := by
      unfold connectedActivityOnType
      exact (Fintype.prod_sum (ι := ↑P.parts)
        (κ := fun B : ↑P.parts ↦ ↑(B.1 : Set V) → α)
        (fun (B : ↑P.parts) (y : ↑(B.1 : Set V) → α) ↦
          (((ursellCoefficient (tupleRelationGraph R hR y) : ℤ) : ℝ)) *
            ∏ i, a (y i))).symm

/-- The ordered hard-core moments are precisely the labelled partition
moments of the connected activities. -/
theorem hardCoreMoment_eq_finpartitionMoment
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) :
    hardCoreMoment R hR a r =
      finpartitionMoment (connectedActivity R hR a)
        (Finset.univ : Finset (Fin r)) := by
  classical
  rw [hardCoreMoment_eq_partition_block_sum]
  unfold finpartitionMoment
  apply Finset.sum_congr rfl
  intro P hP
  rw [sum_tuplePartitionBlockTerm_eq_prod_connectedActivityOnType]
  unfold finpartitionWeight
  calc
    (∏ B : ↑P.parts,
        connectedActivityOnType (V := ↑(B.1 : Set (Fin r))) R hR a) =
        ∏ B : ↑P.parts, connectedActivity R hR a B.1.card := by
      apply Finset.prod_congr rfl
      intro B hB
      simpa using connectedActivityOnType_eq_connectedActivity_card
        (V := ↑(B.1 : Set (Fin r))) R hR a
    _ = ∏ B ∈ P.parts, connectedActivity R hR a B.card :=
      Finset.prod_coe_sort P.parts (fun B ↦ connectedActivity R hR a B.card)

/-- Normalized ordered hard-core moments, i.e. the coefficients of the
hard-core exponential generating function. -/
noncomputable def hardCoreMomentCoefficient
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) : ℝ :=
  hardCoreMoment R hR a r / (r.factorial : ℝ)

/-- Normalized signed connected activities. -/
noncomputable def hardCoreClusterCoefficient
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) : ℝ :=
  connectedActivity R hR a r / (r.factorial : ℝ)

theorem hardCoreMomentCoefficient_eq_partitionMomentCoefficient
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) :
    hardCoreMomentCoefficient R hR a r =
      partitionMomentCoefficient (connectedActivity R hR a) r := by
  unfold hardCoreMomentCoefficient partitionMomentCoefficient
  rw [hardCoreMoment_eq_finpartitionMoment,
    finpartitionMoment_eq_recursivePartitionMoment]
  simp

theorem hardCoreClusterCoefficient_eq_partitionCumulantCoefficient
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) :
    hardCoreClusterCoefficient R hR a r =
      partitionCumulantCoefficient (connectedActivity R hR a) r := rfl

/-- Exact coefficientwise moment--cumulant recurrence for the hard-core
model. -/
theorem hardCore_isMomentCumulantRecurrence
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) :
    IsMomentCumulantRecurrence (hardCoreMomentCoefficient R hR a)
      (hardCoreClusterCoefficient R hR a) := by
  intro r
  rw [hardCoreMomentCoefficient_eq_partitionMomentCoefficient]
  simp_rw [hardCoreMomentCoefficient_eq_partitionMomentCoefficient,
    hardCoreClusterCoefficient_eq_partitionCumulantCoefficient]
  exact partitionMoment_isMomentCumulantRecurrence
    (connectedActivity R hR a) r

/-- Formal differential equation for the hard-core moment and connected
cluster series. -/
theorem derivative_hardCoreMomentSeries_eq_mul
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) :
    PowerSeries.derivative ℝ
        (coefficientPowerSeries (hardCoreMomentCoefficient R hR a)) =
      PowerSeries.derivative ℝ
          (coefficientPowerSeries (hardCoreClusterCoefficient R hR a)) *
        coefficientPowerSeries (hardCoreMomentCoefficient R hR a) :=
  derivative_coefficientPowerSeries_eq_mul
    (hardCore_isMomentCumulantRecurrence R hR a)

end LatinRectangles
