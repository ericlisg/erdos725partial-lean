import LatinRectangles.MatchingExponential
import LatinRectangles.PartitionEnumeration

/-!
# Exact connected pair-of-partitions formula

This file supplies the coefficientwise combinatorics behind the connected
partition formula.  It starts with the partition-lattice Möbius cancellation
which turns equality constraints into injectivity indicators.
-/

open scoped BigOperators

namespace LatinRectangles

set_option maxHeartbeats 2000000

noncomputable local instance connectedPartitionFormulaPropDecidable (p : Prop) :
    Decidable p :=
  Classical.propDecidable p

noncomputable local instance connectedPartitionEdgeSetFintype
    {V : Type*} [Fintype V] (G : SimpleGraph V) : Fintype G.edgeSet :=
  Fintype.ofFinite G.edgeSet

noncomputable local instance connectedPartitionConnectedSubgraphFintype
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (ConnectedSubgraphOf G) :=
  Fintype.ofFinite _

noncomputable def partitionMobiusBlockSequence (k : ℕ) : ℝ :=
  (((-1 : ℤ) ^ (k - 1) * (k - 1).factorial : ℤ) : ℝ)

/-- The block Möbius factor, written independently of any ambient
partition. -/
noncomputable def partitionBlockMobius {α : Type*} (B : Finset α) : ℤ :=
  (-1 : ℤ) ^ (B.card - 1) * (B.card - 1).factorial

/-- Möbius weight of a partition of an arbitrary finite set. -/
noncomputable def finpartitionMobius {V : Type*} [DecidableEq V]
    {s : Finset V} (P : Finpartition s) : ℤ :=
  ∏ B : ↑P.parts, partitionBlockMobius B.1

theorem finpartitionMobius_eq_finpartitionWeight {V : Type*}
    [Fintype V] [DecidableEq V] {s : Finset V} (P : Finpartition s) :
    (finpartitionMobius P : ℝ) =
      finpartitionWeight
        (fun k ↦ ((-1 : ℤ) ^ (k - 1) * (k - 1).factorial : ℤ)) P := by
  unfold finpartitionMobius finpartitionWeight partitionBlockMobius
  simp only [Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  exact Finset.prod_coe_sort P.parts (fun B ↦
    ((-1 : ℝ) ^ (B.1.card - 1) * (B.1.card - 1).factorial))

/-- The signed Möbius sum of all partitions of a finite set. -/
noncomputable def allFinpartitionMobiusSum {V : Type*} [Fintype V]
    [DecidableEq V] (s : Finset V) : ℤ :=
  ∑ P : Finpartition s, finpartitionMobius P

/-- Recurrence for the total Möbius sum. -/
theorem allFinpartitionMobiusSum_cast_eq_recursive {V : Type*}
    [Fintype V] [DecidableEq V] (s : Finset V) :
    (allFinpartitionMobiusSum s : ℝ) =
      recursivePartitionMoment
        (fun k ↦ ((-1 : ℤ) ^ (k - 1) * (k - 1).factorial : ℤ)) s.card := by
  rw [allFinpartitionMobiusSum, Int.cast_sum,
    ← finpartitionMoment_eq_recursivePartitionMoment
      (fun k ↦ ((-1 : ℤ) ^ (k - 1) * (k - 1).factorial : ℤ)) s]
  unfold finpartitionMoment
  apply Finset.sum_congr rfl
  intro P hP
  exact finpartitionMobius_eq_finpartitionWeight P

/-- The total Möbius mass of a partition lattice is one in cardinalities
zero and one, and zero in every larger cardinality. -/
theorem recursivePartitionMoment_partitionMobiusBlockSequence (n : ℕ) :
    recursivePartitionMoment partitionMobiusBlockSequence n =
      if n ≤ 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | m
      · simp [recursivePartitionMoment]
      · rcases m with _ | q
        · simp [recursivePartitionMoment, partitionMobiusBlockSequence]
        · rw [recursivePartitionMoment]
          rw [if_neg (by omega : ¬q + 2 ≤ 1)]
          let F : ℕ → ℝ := fun k ↦
            (q + 1).choose k * partitionMobiusBlockSequence (k + 1) *
              recursivePartitionMoment partitionMobiusBlockSequence (q + 1 - k)
          change ∑ k ∈ Finset.range (q + 2), F k = 0
          have hlast : q + 1 ∈ Finset.range (q + 2) := by simp
          rw [Finset.sum_eq_add_sum_diff_singleton hlast]
          have hprev : q ∈ Finset.range (q + 2) \ {q + 1} := by simp
          rw [Finset.sum_eq_add_sum_diff_singleton hprev]
          have hrest :
              ∑ k ∈ (Finset.range (q + 2) \ {q + 1}) \ {q}, F k = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            have hkdata := Finset.mem_sdiff.mp hk
            have hkfirst := Finset.mem_sdiff.mp hkdata.1
            have hkrange : k < q + 2 := Finset.mem_range.mp hkfirst.1
            have hkneLast : k ≠ q + 1 := by simpa using hkfirst.2
            have hknePrev : k ≠ q := by simpa using hkdata.2
            have hsub : 2 ≤ q + 1 - k := by omega
            simp only [F]
            rw [ih (q + 1 - k) (by omega),
              if_neg (by omega : ¬q + 1 - k ≤ 1)]
            ring
          rw [hrest, add_zero]
          simp only [F, Nat.choose_self, Nat.cast_one, one_mul,
            Nat.choose_succ_self_right, Nat.cast_add]
          rw [show q + 1 - (q + 1) = 0 by omega,
            show q + 1 - q = 1 by omega]
          rw [show recursivePartitionMoment partitionMobiusBlockSequence 0 = 1 by
            simp [recursivePartitionMoment]]
          rw [show recursivePartitionMoment partitionMobiusBlockSequence 1 = 1 by
            simp [recursivePartitionMoment, partitionMobiusBlockSequence]]
          simp only [partitionMobiusBlockSequence]
          push_cast
          simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          ring

/-- The unfiltered partition-lattice Möbius cancellation, in the exact
integer-valued form used below. -/
theorem allFinpartitionMobiusSum_eq_ite {V : Type*} [Fintype V]
    [DecidableEq V] (s : Finset V) :
    allFinpartitionMobiusSum s = if s.card ≤ 1 then 1 else 0 := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ ↦ (z : ℝ)))
  rw [allFinpartitionMobiusSum_cast_eq_recursive]
  simpa only [partitionMobiusBlockSequence, Int.cast_ite, Int.cast_one,
    Int.cast_zero] using
      recursivePartitionMoment_partitionMobiusBlockSequence s.card

/-! ## Refinements factor independently over the coarse blocks -/

/-- Restrict a refining partition to one block of the coarser partition. -/
noncomputable def refinementOnPart {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset V} (P K : Finpartition s) (hPK : P ≤ K)
    (C : ↑K.parts) : Finpartition C.1 := by
  refine Finpartition.ofSubset P
    (parts := P.parts.filter fun B : Finset V ↦ B ⊆ C.1)
    (Finset.filter_subset _ _) ?_
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rw [Finset.mem_sup] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    exact (Finset.mem_filter.mp hB).2 hxB
  · intro hxC
    obtain ⟨B, hBP, hxB⟩ := P.exists_mem (K.le C.2 hxC)
    obtain ⟨D, hDK, hBD⟩ := hPK hBP
    have hDC : D = C.1 :=
      K.eq_of_mem_parts hDK C.2 (hBD hxB) hxC
    rw [Finset.mem_sup]
    exact ⟨B, Finset.mem_filter.mpr ⟨hBP, by simpa [hDC] using hBD⟩, hxB⟩

@[simp] theorem refinementOnPart_parts {V : Type*} [Fintype V]
    [DecidableEq V] {s : Finset V} (P K : Finpartition s) (hPK : P ≤ K)
    (C : ↑K.parts) :
    (refinementOnPart P K hPK C).parts =
      P.parts.filter fun B ↦ B ⊆ C.1 := rfl

/-- Refining a partition is equivalent to choosing a partition independently
inside every coarse block. -/
noncomputable def refinementFamilyEquiv {V : Type*} [Fintype V]
    [DecidableEq V] {s : Finset V} (K : Finpartition s) :
    {P : Finpartition s // P ≤ K} ≃
      ((C : ↑K.parts) → Finpartition C.1) where
  toFun P C := refinementOnPart P.1 K P.2 C
  invFun Q := ⟨K.bind (fun C hC ↦ Q ⟨C, hC⟩), by
    intro B hB
    rw [Finpartition.mem_bind] at hB
    obtain ⟨C, hCK, hBC⟩ := hB
    exact ⟨C, hCK, (Q ⟨C, hCK⟩).le hBC⟩⟩
  left_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    ext B
    rw [Finpartition.mem_bind]
    constructor
    · rintro ⟨C, hCK, hB⟩
      exact (by
        simpa only [refinementOnPart_parts, Finset.mem_filter] using hB :
          B ∈ P.1.parts ∧ B ⊆ C).1
    · intro hBP
      obtain ⟨C, hCK, hBC⟩ := P.2 hBP
      exact ⟨C, hCK, by
        rw [refinementOnPart_parts, Finset.mem_filter]
        exact ⟨hBP, hBC⟩⟩
  right_inv Q := by
    funext C
    apply Finpartition.ext
    ext B
    rw [refinementOnPart_parts, Finset.mem_filter, Finpartition.mem_bind]
    constructor
    · rintro ⟨⟨A, hAK, hBA⟩, hBC⟩
      obtain ⟨x, hxB⟩ := (Q ⟨A, hAK⟩).nonempty_of_mem_parts hBA
      have hAC : A = C.1 := K.eq_of_mem_parts hAK C.2
        ((Q ⟨A, hAK⟩).le hBA hxB) (hBC hxB)
      subst A
      simpa only using hBA
    · intro hBQ
      refine ⟨⟨C.1, C.2, ?_⟩, (Q C).le hBQ⟩
      simpa only using hBQ

/-- The Möbius weight of a juxtaposition is the product of the weights of
its component partitions. -/
theorem finpartitionMobius_bind {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset V} (K : Finpartition s)
    (Q : (C : ↑K.parts) → Finpartition C.1) :
    finpartitionMobius
        (K.bind (fun C hC ↦ Q ⟨C, hC⟩)) =
      ∏ C : ↑K.parts, finpartitionMobius (Q C) := by
  classical
  unfold finpartitionMobius
  rw [Finset.prod_coe_sort]
  rw [Finpartition.bind_parts]
  rw [Finset.prod_biUnion]
  · change (∏ C : ↑K.parts,
        ∏ B ∈ (Q C).parts, partitionBlockMobius B) = _
    apply Fintype.prod_congr
    intro C
    exact (Finset.prod_coe_sort (Q C).parts
      (fun B ↦ partitionBlockMobius B)).symm
  · intro A hA B hB hAB
    apply Finset.disjoint_left.mpr
    intro D hDA hDB
    have hDne : D ≠ ∅ :=
      (Q A).ne_empty hDA
    have hsubA := (Q A).le hDA
    have hsubB := (Q B).le hDB
    apply hDne
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Finset.disjoint_left.mp (K.disjoint A.2 B.2 (by
      intro h
      apply hAB
      exact Subtype.ext h)) (hsubA hx) (hsubB hx)

/-- Sum of the partition Möbius function over the lower interval below
`K`. -/
noncomputable def refinementMobiusSum {V : Type*} [Fintype V]
    [DecidableEq V] {s : Finset V} (K : Finpartition s) : ℤ :=
  by
    classical
    exact ∑ P : {P : Finpartition s // P ≤ K}, finpartitionMobius P.1

theorem refinementMobiusSum_eq_prod {V : Type*} [Fintype V]
    [DecidableEq V] {s : Finset V} (K : Finpartition s) :
    refinementMobiusSum K =
      ∏ C : ↑K.parts, allFinpartitionMobiusSum C.1 := by
  classical
  unfold refinementMobiusSum
  calc
    (∑ P : {P : Finpartition s // P ≤ K}, finpartitionMobius P.1) =
        ∑ Q : ((C : ↑K.parts) → Finpartition C.1),
          finpartitionMobius
            (K.bind (fun C hC ↦ Q ⟨C, hC⟩)) := by
      apply Fintype.sum_equiv (refinementFamilyEquiv K)
      intro P
      exact congrArg finpartitionMobius
        (congrArg Subtype.val ((refinementFamilyEquiv K).left_inv P)).symm
    _ = ∑ Q : ((C : ↑K.parts) → Finpartition C.1),
          ∏ C : ↑K.parts, finpartitionMobius (Q C) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      exact finpartitionMobius_bind K Q
    _ = ∏ C : ↑K.parts,
          ∑ P : Finpartition C.1, finpartitionMobius P := by
      rw [Fintype.prod_sum]
    _ = _ := by rfl

/-- The lower-interval Möbius sum is one only for the discrete partition,
and vanishes for every partition containing a nonsingleton block. -/
theorem refinementMobiusSum_eq_ite {V : Type*} [Fintype V]
    [DecidableEq V] {s : Finset V} (K : Finpartition s) :
    refinementMobiusSum K =
      if ∀ C : ↑K.parts, C.1.card ≤ 1 then 1 else 0 := by
  rw [refinementMobiusSum_eq_prod]
  simp_rw [allFinpartitionMobiusSum_eq_ite]
  by_cases h : ∀ C : ↑K.parts, C.1.card ≤ 1
  · simp [h]
  · have hnot := h
    push_neg at h
    obtain ⟨C, hC⟩ := h
    rw [if_neg hnot]
    apply Finset.prod_eq_zero (Finset.mem_univ C)
    simp [hC]

/-! ## The partition-lattice injectivity indicator -/

/-- Equality classes of a function, as a partition of its finite domain. -/
noncomputable def functionKernelPartition {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) :
    Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

theorem mem_functionKernelPartition_part_iff {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) (x y : V) :
    y ∈ (functionKernelPartition f).part x ↔ f x = f y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The kernel partition is discrete precisely when the function is
injective. -/
theorem kernelBlocks_subsingleton_iff_injective {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) :
    (∀ C : ↑(functionKernelPartition f).parts, C.1.card ≤ 1) ↔
      Function.Injective f := by
  classical
  constructor
  · intro h x y hxy
    let C : ↑(functionKernelPartition f).parts :=
      ⟨(functionKernelPartition f).part x,
        (functionKernelPartition f).part_mem.mpr (Finset.mem_univ x)⟩
    have hxC : x ∈ C.1 :=
      (functionKernelPartition f).mem_part (Finset.mem_univ x)
    have hyC : y ∈ C.1 :=
      (mem_functionKernelPartition_part_iff f x y).mpr hxy
    exact Finset.card_le_one.mp (h C) x hxC y hyC
  · intro hf C
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hfx : f x = f y := by
      have hxpart : (functionKernelPartition f).part x = C.1 :=
        (functionKernelPartition f).part_eq_of_mem C.2 hx
      rw [← mem_functionKernelPartition_part_iff f]
      rw [hxpart]
      exact hy
    exact hf hfx

theorem partitionMobius_eq_finpartitionMobius {r : ℕ}
    (P : LabelPartition r) :
    partitionMobius P = finpartitionMobius P := by
  unfold partitionMobius finpartitionMobius partitionBlockMobius
  rfl

/-- Möbius inversion on the partition lattice: summing the bottom-to-`ker f`
Möbius weights gives the injectivity indicator. -/
theorem partitionMobius_injectivity_indicator {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) :
    (∑ P : Finpartition (Finset.univ : Finset V),
        if P ≤ functionKernelPartition f then finpartitionMobius P else 0) =
      if Function.Injective f then 1 else 0 := by
  classical
  let K := functionKernelPartition f
  calc
    (∑ P : Finpartition (Finset.univ : Finset V),
        if P ≤ K then finpartitionMobius P else 0) =
        refinementMobiusSum K := by
      rw [refinementMobiusSum]
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]
    _ = if ∀ C : ↑K.parts, C.1.card ≤ 1 then 1 else 0 :=
      refinementMobiusSum_eq_ite K
    _ = if Function.Injective f then 1 else 0 := by
      by_cases h : Function.Injective f
      · simp [h, (kernelBlocks_subsingleton_iff_injective f).mpr h]
      · have hnblocks : ¬∀ C : ↑K.parts, C.1.card ≤ 1 := by
          intro hblocks
          exact h ((kernelBlocks_subsingleton_iff_injective f).mp hblocks)
        simp only [if_neg h, if_neg hnblocks]

/-- The same indicator in the paper's notation for partitions of `Fin r`. -/
theorem labelPartitionMobius_injectivity_indicator {r : ℕ} {W : Type*}
    (f : Fin r → W) :
    (∑ P : LabelPartition r,
        if P ≤ functionKernelPartition f then partitionMobius P else 0) =
      if Function.Injective f then 1 else 0 := by
  simpa only [partitionMobius_eq_finpartitionMobius] using
    partitionMobius_injectivity_indicator f

/-! ## Equality constraints are block labelings -/

theorem labelPartition_le_kernel_iff {r : ℕ} {W : Type*}
    (P : LabelPartition r) (f : Fin r → W) :
    P ≤ functionKernelPartition f ↔
      ∀ x y : Fin r, partitionBlock P x = partitionBlock P y → f x = f y := by
  classical
  constructor
  · intro h x y hblock
    let B := partitionBlock P x
    obtain ⟨C, hCK, hBC⟩ := h B.2
    have hxC : x ∈ C := hBC (partitionBlock_mem P x)
    have hyB : y ∈ B.1 := by
      change y ∈ (partitionBlock P x).1
      rw [hblock]
      exact partitionBlock_mem P y
    have hyC : y ∈ C := hBC hyB
    have hCpart : C = (functionKernelPartition f).part x :=
      ((functionKernelPartition f).part_eq_of_mem hCK hxC).symm
    rw [← mem_functionKernelPartition_part_iff f]
    rw [← hCpart]
    exact hyC
  · intro h B hBP
    obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hBP
    refine ⟨(functionKernelPartition f).part x,
      (functionKernelPartition f).part_mem.mpr (Finset.mem_univ x), ?_⟩
    intro y hyB
    rw [mem_functionKernelPartition_part_iff]
    apply h x y
    apply Subtype.ext
    exact (P.part_eq_of_mem hBP hxB).trans
      (P.part_eq_of_mem hBP hyB).symm

/-- A function constant on the blocks of `P` is uniquely the pullback of a
function on the finite block type. -/
noncomputable def partitionBlockLabelingEquiv {r : ℕ} {W : Type*}
    (P : LabelPartition r) :
    (↑P.parts → W) ≃
      {f : Fin r → W // P ≤ functionKernelPartition f} where
  toFun α := ⟨fun x ↦ α (partitionBlock P x), by
    rw [labelPartition_le_kernel_iff]
    intro x y hxy
    rw [hxy]⟩
  invFun f B := f.1 (Classical.choose (P.nonempty_of_mem_parts B.2))
  left_inv α := by
    funext B
    let x := Classical.choose (P.nonempty_of_mem_parts B.2)
    have hx := Classical.choose_spec (P.nonempty_of_mem_parts B.2)
    change α (partitionBlock P x) = α B
    congr 1
    exact partitionBlock_eq_of_mem P x B hx
  right_inv f := by
    apply Subtype.ext
    funext x
    let y := Classical.choose
      (P.nonempty_of_mem_parts (partitionBlock P x).2)
    have hy := Classical.choose_spec
      (P.nonempty_of_mem_parts (partitionBlock P x).2)
    change f.1 y = f.1 x
    apply (labelPartition_le_kernel_iff P f.1).mp f.2
    apply Subtype.ext
    exact (P.part_eq_of_mem (partitionBlock P x).2 hy).trans
      (P.part_eq_of_mem (partitionBlock P x).2
        (partitionBlock_mem P x)).symm

theorem sum_partitionBlockLabelings_eq_sum_kernelIndicator
    {r : ℕ} {W R : Type*} [Fintype W] [AddCommMonoid R]
    (P : LabelPartition r) (F : (Fin r → W) → R) :
    (∑ α : ↑P.parts → W, F (fun x ↦ α (partitionBlock P x))) =
      ∑ f : Fin r → W,
        if P ≤ functionKernelPartition f then F f else 0 := by
  classical
  calc
    (∑ α : ↑P.parts → W, F (fun x ↦ α (partitionBlock P x))) =
        ∑ f : {f : Fin r → W // P ≤ functionKernelPartition f}, F f.1 := by
      apply Fintype.sum_equiv (partitionBlockLabelingEquiv P)
      intro α
      rfl
    _ = ∑ f : Fin r → W,
        if P ≤ functionKernelPartition f then F f else 0 := by
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]

/-- The contraction is exactly the unrestricted tuple sum with the two
partition equality constraints inserted. -/
theorem partitionContraction_eq_kernelIndicator_sum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r) :
    partitionContraction E ρ σ =
      ∑ f : Fin r → Fin n,
        ∑ g : Fin r → Fin n,
          if ρ ≤ functionKernelPartition f ∧
              σ ≤ functionKernelPartition g then
            ∏ l, E (f l) (g l)
          else 0 := by
  classical
  unfold partitionContraction
  rw [sum_partitionBlockLabelings_eq_sum_kernelIndicator
    (P := ρ)
    (F := fun f ↦ ∑ β : ↑σ.parts → Fin n,
      ∏ l, E (f l) (β (partitionBlock σ l)))]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hρ : ρ ≤ functionKernelPartition f
  · rw [if_pos hρ]
    rw [sum_partitionBlockLabelings_eq_sum_kernelIndicator
      (P := σ) (F := fun g ↦ ∏ l, E (f l) (g l))]
    apply Finset.sum_congr rfl
    intro g hg
    by_cases hσ : σ ≤ functionKernelPartition g <;> simp [hρ, hσ]
  · rw [if_neg hρ]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    simp [hρ]

theorem labelPartitionMobius_injectivity_indicator_real {r : ℕ}
    {W : Type*} (f : Fin r → W) :
    (∑ P : LabelPartition r,
        if P ≤ functionKernelPartition f then (partitionMobius P : ℝ) else 0) =
      if Function.Injective f then 1 else 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℝ))
    (labelPartitionMobius_injectivity_indicator f)
  simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] using h

/-- The all-pairs partition expression is the ordered matching moment.  This
is the exact polynomial identity before taking connected components. -/
theorem partitionPairMoment_eq_orderedMatchingSum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
          partitionContraction E ρ σ) =
      orderedMatchingSum (r := r) E := by
  classical
  simp_rw [partitionContraction_eq_kernelIndicator_sum, Finset.mul_sum]
  have hswap :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          ∑ f : Fin r → Fin n,
            ∑ g : Fin r → Fin n,
              (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                (if ρ ≤ functionKernelPartition f ∧
                    σ ≤ functionKernelPartition g then
                  ∏ l, E (f l) (g l)
                else 0)) =
        ∑ f : Fin r → Fin n,
          ∑ g : Fin r → Fin n,
            ∑ ρ : LabelPartition r,
              ∑ σ : LabelPartition r,
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l)
                  else 0) := by
    calc
      _ = ∑ ρ : LabelPartition r,
          ∑ f : Fin r → Fin n,
            ∑ σ : LabelPartition r,
              ∑ g : Fin r → Fin n,
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l)
                  else 0) := by
            apply Finset.sum_congr rfl
            intro ρ hρ
            exact Finset.sum_comm
      _ = ∑ f : Fin r → Fin n,
          ∑ ρ : LabelPartition r,
            ∑ σ : LabelPartition r,
              ∑ g : Fin r → Fin n,
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l)
                  else 0) := Finset.sum_comm
      _ = ∑ f : Fin r → Fin n,
          ∑ ρ : LabelPartition r,
            ∑ g : Fin r → Fin n,
              ∑ σ : LabelPartition r,
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l)
                  else 0) := by
            apply Finset.sum_congr rfl
            intro f hf
            apply Finset.sum_congr rfl
            intro ρ hρ
            exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f hf
        exact Finset.sum_comm
  rw [hswap]
  unfold orderedMatchingSum
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  let W : ℝ := ∏ l, E (f l) (g l)
  have hfactor :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
            (if ρ ≤ functionKernelPartition f ∧
                σ ≤ functionKernelPartition g then W else 0)) =
        (∑ ρ : LabelPartition r,
            if ρ ≤ functionKernelPartition f then
              (partitionMobius ρ : ℝ) else 0) *
          (∑ σ : LabelPartition r,
            if σ ≤ functionKernelPartition g then
              (partitionMobius σ : ℝ) else 0) * W := by
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    by_cases a : ρ ≤ functionKernelPartition f
    · simp only [a, true_and, if_true]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases b : σ ≤ functionKernelPartition g <;> simp [b]
    · simp [a]
  change (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
            (if ρ ≤ functionKernelPartition f ∧
                σ ≤ functionKernelPartition g then W else 0)) = _
  rw [hfactor, labelPartitionMobius_injectivity_indicator_real,
    labelPartitionMobius_injectivity_indicator_real]
  by_cases hf' : Function.Injective f <;>
    by_cases hg' : Function.Injective g <;> simp [hf', hg', W]

/-- Factorially normalized all-pairs coefficient. -/
noncomputable def partitionPairMomentCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  (1 / (r.factorial : ℝ)) *
    ∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
          partitionContraction E ρ σ

/-- The pair-of-partitions moment is exactly the matching-polynomial
coefficient. -/
theorem partitionPairMomentCoefficient_eq_matchingSubsetCoefficient
    {n r : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    partitionPairMomentCoefficient E r = matchingSubsetCoefficient E r := by
  rw [partitionPairMomentCoefficient,
    partitionPairMoment_eq_orderedMatchingSum,
    orderedMatchingSum_eq_factorial_mul_matchingSubsetCoefficient]
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Consequently the exact all-pairs partition moments have the already
formalized hard-core connected activities as their cumulants. -/
theorem partitionPairMoment_isMomentCumulantRecurrence {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsMomentCumulantRecurrence (partitionPairMomentCoefficient E)
      (matchingClusterCoefficient E) := by
  rw [show partitionPairMomentCoefficient E = matchingSubsetCoefficient E by
    funext r
    exact partitionPairMomentCoefficient_eq_matchingSubsetCoefficient E]
  exact matching_isMomentCumulantRecurrence E

/-- Cumulants in positive degree are uniquely determined by the moment
sequence once the degree-zero moment is one. -/
theorem momentCumulantRecurrence_unique_positive {a b c : ℕ → ℝ}
    (ha0 : a 0 = 1) (hb : IsMomentCumulantRecurrence a b)
    (hc : IsMomentCumulantRecurrence a c) :
    ∀ r, 1 ≤ r → b r = c r := by
  intro r hr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hb' := hb n
      have hc' := hc n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j ↦ (b (k + 1) * (k + 1 : ℝ)) * a j)] at hb'
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j ↦ (c (k + 1) * (k + 1 : ℝ)) * a j)] at hc'
      rw [Finset.sum_range_succ] at hb' hc'
      have hprefix :
          (∑ k ∈ Finset.range n,
              (b (k + 1) * (k + 1 : ℝ)) * a (n - k)) =
            ∑ k ∈ Finset.range n,
              (c (k + 1) * (k + 1 : ℝ)) * a (n - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [show b (k + 1) = c (k + 1) by
          simpa only [Nat.add_comm] using
            ih k (Finset.mem_range.mp hk) (by omega)]
      rw [hprefix] at hb'
      simp only [Nat.sub_self, ha0, mul_one] at hb' hc'
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hlast : b (n + 1) = c (n + 1) := by
        have hmul : (b (n + 1) - c (n + 1)) * (n + 1 : ℝ) = 0 := by
          linarith [hb', hc']
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hn)
      simpa only [Nat.add_comm] using hlast

/-! ## Alternating connected graphs on a complete graph -/

noncomputable def completeUrsellSequence (r : ℕ) : ℝ :=
  ((ursellCoefficient (⊤ : SimpleGraph (Fin r)) : ℤ) : ℝ)

theorem ursellCoefficient_top_eq_completeUrsellSequence
    {V : Type*} [Fintype V] [DecidableEq V] :
    ((ursellCoefficient (⊤ : SimpleGraph V) : ℤ) : ℝ) =
      completeUrsellSequence (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have h := ursellCoefficient_simpleGraph e (⊤ : SimpleGraph V)
  have htop : e.simpleGraph (⊤ : SimpleGraph V) = ⊤ := by
    ext x y
    simp [Equiv.simpleGraph_apply]
  rw [htop] at h
  exact congrArg (fun z : ℤ ↦ (z : ℝ)) h.symm

theorem finpartitionMoment_completeUrsellSequence (r : ℕ) :
    finpartitionMoment completeUrsellSequence
        (Finset.univ : Finset (Fin r)) =
      if r ≤ 1 then 1 else 0 := by
  classical
  have hgraph := graphBotIndicator_eq_partition_product
    (⊤ : SimpleGraph (Fin r))
  have hreal := congrArg (fun z : ℤ ↦ (z : ℝ)) hgraph
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_sum, Int.cast_prod] at hreal
  have hblocks :
      (∑ P : LabelPartition r,
        ∏ B : ↑P.parts,
          ((ursellCoefficient
            ((⊤ : SimpleGraph (Fin r)).induce (B.1 : Set (Fin r))) : ℤ) : ℝ)) =
        finpartitionMoment completeUrsellSequence
          (Finset.univ : Finset (Fin r)) := by
    unfold finpartitionMoment finpartitionWeight
    apply Finset.sum_congr rfl
    intro P hP
    conv_rhs => rw [← Finset.prod_coe_sort]
    apply Fintype.prod_congr
    intro B
    have htop :
        (⊤ : SimpleGraph (Fin r)).induce (B.1 : Set (Fin r)) = ⊤ := by
      ext x y
      simp
    rw [htop, ursellCoefficient_top_eq_completeUrsellSequence]
    simp
  rw [hblocks] at hreal
  rw [← hreal]
  by_cases hr : r ≤ 1
  · haveI : Subsingleton (Fin r) :=
      ⟨fun x y ↦ Fin.eq_of_val_eq (by omega)⟩
    have htb : (⊤ : SimpleGraph (Fin r)) = ⊥ := Subsingleton.elim _ _
    simp [hr, htb]
  · have htb : (⊤ : SimpleGraph (Fin r)) ≠ ⊥ := by
      intro h
      have hAdj := congrArg
        (fun G : SimpleGraph (Fin r) ↦ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) h
      simp at hAdj
    simp [hr, htb]

/-- The alternating sum of connected spanning subgraphs of a complete
graph is the classical partition-lattice block Möbius factor. -/
theorem completeUrsellSequence_eq_partitionMobiusBlockSequence
    {r : ℕ} (hr : 1 ≤ r) :
    completeUrsellSequence r = partitionMobiusBlockSequence r := by
  let Au := partitionMomentCoefficient completeUrsellSequence
  let Am := partitionMomentCoefficient partitionMobiusBlockSequence
  let Bu := partitionCumulantCoefficient completeUrsellSequence
  let Bm := partitionCumulantCoefficient partitionMobiusBlockSequence
  have hmom : Au = Am := by
    funext n
    unfold Au Am partitionMomentCoefficient
    have hu := finpartitionMoment_completeUrsellSequence n
    rw [finpartitionMoment_eq_recursivePartitionMoment] at hu
    simp only [Finset.card_univ, Fintype.card_fin] at hu
    have hm := recursivePartitionMoment_partitionMobiusBlockSequence n
    rw [hu, hm]
  have hu : IsMomentCumulantRecurrence Au Bu :=
    partitionMoment_isMomentCumulantRecurrence completeUrsellSequence
  have hm : IsMomentCumulantRecurrence Am Bm :=
    partitionMoment_isMomentCumulantRecurrence partitionMobiusBlockSequence
  have huniq := momentCumulantRecurrence_unique_positive
    (a := Au) (b := Bu) (c := Bm) (by
      unfold Au partitionMomentCoefficient
      simp [recursivePartitionMoment]) hu (by simpa only [hmom] using hm) r hr
  unfold Bu Bm partitionCumulantCoefficient at huniq
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac] at huniq
  exact huniq

def functionEqualityGraph {V W : Type*} [Fintype V] [DecidableEq V]
    (f : V → W) : SimpleGraph V :=
  tupleRelationGraph (fun x y : W ↦ x = y) (fun _ _ h ↦ h.symm) f

theorem functionEqualityGraph_adj {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) {x y : V} :
    (functionEqualityGraph f).Adj x y ↔ x ≠ y ∧ f x = f y := by
  rfl

theorem functionEqualityGraph_reachable_imp_eq {V W : Type*} [Fintype V]
    [DecidableEq V] (f : V → W) {x y : V}
    (h : (functionEqualityGraph f).Reachable x y) : f x = f y := by
  apply h.elim
  intro p
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      exact (functionEqualityGraph_adj f).mp huv |>.2 |>.trans (ih p.reachable)

theorem ursellCoefficient_eq_zero_of_not_connected
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hH : ¬H.Connected) : ursellCoefficient H = 0 := by
  classical
  unfold ursellCoefficient
  apply Finset.sum_eq_zero
  intro G hG
  by_cases h : G.Connected ∧ G ≤ H
  · exact (hH (h.1.mono h.2)).elim
  · simp [h]

/-- A partition Möbius factor with the equality constraint `P ≤ ker f`
is the product of complete connected-graph sums on its blocks. -/
theorem partitionMobius_kernelIndicator_eq_prod_ursell {r : ℕ}
    {W : Type*} (f : Fin r → W) (P : LabelPartition r) :
    (if P ≤ functionKernelPartition f then (partitionMobius P : ℝ) else 0) =
      ∏ B : ↑P.parts,
        ((ursellCoefficient
          ((functionEqualityGraph f).induce (B.1 : Set (Fin r))) : ℤ) : ℝ) := by
  classical
  by_cases hP : P ≤ functionKernelPartition f
  · rw [if_pos hP]
    unfold partitionMobius
    simp only [Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    apply Finset.prod_congr rfl
    intro B hB
    have hconst : ∀ x y : ↑(B.1 : Set (Fin r)), f x.1 = f y.1 := by
      intro x y
      apply (labelPartition_le_kernel_iff P f).mp hP x.1 y.1
      apply Subtype.ext
      exact (P.part_eq_of_mem B.2 x.2).trans
        (P.part_eq_of_mem B.2 y.2).symm
    have htop :
        (functionEqualityGraph f).induce (B.1 : Set (Fin r)) = ⊤ := by
      ext x y
      change (x.1 ≠ y.1 ∧ f x.1 = f y.1) ↔ x ≠ y
      constructor
      · intro h hxy
        exact h.1 (congrArg Subtype.val hxy)
      · intro hxy
        exact ⟨fun h ↦ hxy (Subtype.ext h), hconst x y⟩
    rw [htop, ursellCoefficient_top_eq_completeUrsellSequence,
      completeUrsellSequence_eq_partitionMobiusBlockSequence]
    · simp [partitionMobiusBlockSequence]
    · simpa using (P.nonempty_of_mem_parts B.2).card_pos
  · rw [if_neg hP]
    rw [labelPartition_le_kernel_iff] at hP
    push_neg at hP
    obtain ⟨x, y, hxy, hfxy⟩ := hP
    let B := partitionBlock P x
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ B)
    norm_cast
    apply ursellCoefficient_eq_zero_of_not_connected
    intro hconn
    let xB : ↑(B.1 : Set (Fin r)) := ⟨x, partitionBlock_mem P x⟩
    let yB : ↑(B.1 : Set (Fin r)) := ⟨y, by
      change y ∈ (partitionBlock P x).1
      rw [hxy]
      exact partitionBlock_mem P y⟩
    have hreach := hconn.preconnected xB yB
    exact hfxy (functionEqualityGraph_reachable_imp_eq
      (fun z : ↑(B.1 : Set (Fin r)) ↦ f z.1) (by
        apply hreach.mono
        intro u v huv
        simpa [SimpleGraph.induce_adj, functionEqualityGraph] using huv))

/-! ## Incidence connectivity versus unions of component graphs -/

noncomputable def incidenceVertexRepresentative {r : ℕ}
    (ρ σ : LabelPartition r) : ↑ρ.parts ⊕ ↑σ.parts → Fin r
  | Sum.inl B => Classical.choose (ρ.nonempty_of_mem_parts B.2)
  | Sum.inr B => Classical.choose (σ.nonempty_of_mem_parts B.2)

theorem incidenceVertexRepresentative_mem {r : ℕ}
    (ρ σ : LabelPartition r) (u : ↑ρ.parts ⊕ ↑σ.parts) :
    incidenceVertexRepresentative ρ σ u ∈
      match u with | Sum.inl B => B.1 | Sum.inr B => B.1 := by
  cases u with
  | inl B => exact Classical.choose_spec (ρ.nonempty_of_mem_parts B.2)
  | inr B => exact Classical.choose_spec (σ.nonempty_of_mem_parts B.2)

theorem graph_reachable_of_same_partition_block {r : ℕ}
    (G : SimpleGraph (Fin r)) (P : LabelPartition r)
    (hP : graphComponentPartition G = P) (B : ↑P.parts)
    {x y : Fin r} (hx : x ∈ B.1) (hy : y ∈ B.1) :
    G.Reachable x y := by
  rw [← graphComponentPartition_part_eq_iff G]
  rw [hP]
  exact (P.part_eq_of_mem B.2 hx).trans (P.part_eq_of_mem B.2 hy).symm

theorem incidenceAdj_representatives_reachable_union {r : ℕ}
    (ρ σ : LabelPartition r) (A B : SimpleGraph (Fin r))
    (hA : graphComponentPartition A = ρ)
    (hB : graphComponentPartition B = σ)
    {u v : ↑ρ.parts ⊕ ↑σ.parts}
    (huv : (partitionIncidenceGraph ρ σ).Adj u v) :
    (A ⊔ B).Reachable (incidenceVertexRepresentative ρ σ u)
      (incidenceVertexRepresentative ρ σ v) := by
  cases u with
  | inl U =>
      cases v with
      | inl V => simp [partitionIncidenceGraph] at huv
      | inr V =>
          obtain ⟨l, hlU, hlV⟩ := huv
          exact (graph_reachable_of_same_partition_block A ρ hA U
              (incidenceVertexRepresentative_mem ρ σ (Sum.inl U)) hlU).mono
                le_sup_left |>.trans
            ((graph_reachable_of_same_partition_block B σ hB V hlV
              (incidenceVertexRepresentative_mem ρ σ (Sum.inr V))).mono
                le_sup_right)
  | inr U =>
      cases v with
      | inl V =>
          obtain ⟨l, hlV, hlU⟩ := huv
          exact (graph_reachable_of_same_partition_block B σ hB U
              (incidenceVertexRepresentative_mem ρ σ (Sum.inr U)) hlU).mono
                le_sup_right |>.trans
            ((graph_reachable_of_same_partition_block A ρ hA V hlV
              (incidenceVertexRepresentative_mem ρ σ (Sum.inl V))).mono
                le_sup_left)
      | inr V => simp [partitionIncidenceGraph] at huv

theorem incidenceReachable_representatives_reachable_union {r : ℕ}
    (ρ σ : LabelPartition r) (A B : SimpleGraph (Fin r))
    (hA : graphComponentPartition A = ρ)
    (hB : graphComponentPartition B = σ)
    {u v : ↑ρ.parts ⊕ ↑σ.parts}
    (huv : (partitionIncidenceGraph ρ σ).Reachable u v) :
    (A ⊔ B).Reachable (incidenceVertexRepresentative ρ σ u)
      (incidenceVertexRepresentative ρ σ v) := by
  let rec walkReach {u v : ↑ρ.parts ⊕ ↑σ.parts}
      (p : (partitionIncidenceGraph ρ σ).Walk u v) :
      (A ⊔ B).Reachable (incidenceVertexRepresentative ρ σ u)
        (incidenceVertexRepresentative ρ σ v) :=
    match p with
    | .nil => SimpleGraph.Reachable.refl _
    | .cons h p =>
        (incidenceAdj_representatives_reachable_union ρ σ A B hA hB h).trans
          (walkReach p)
  exact huv.elim walkReach

theorem unionReachable_imp_incidenceReachable {r : ℕ}
    (ρ σ : LabelPartition r) (A B : SimpleGraph (Fin r))
    (hA : graphComponentPartition A = ρ)
    (hB : graphComponentPartition B = σ)
    {x y : Fin r} (hxy : (A ⊔ B).Reachable x y) :
    (partitionIncidenceGraph ρ σ).Reachable
      (Sum.inl (partitionBlock ρ x)) (Sum.inl (partitionBlock ρ y)) := by
  have edgeReach : ∀ {x y : Fin r}, (A ⊔ B).Adj x y →
      (partitionIncidenceGraph ρ σ).Reachable
        (Sum.inl (partitionBlock ρ x))
        (Sum.inl (partitionBlock ρ y)) := by
    intro x y hxy
    have hedge : A.Adj x y ∨ B.Adj x y := by simpa using hxy
    rcases hedge with hxyA | hxyB
    · have hpart : partitionBlock ρ x = partitionBlock ρ y := by
        apply Subtype.ext
        change ρ.part x = ρ.part y
        rw [← hA, graphComponentPartition_part_eq_iff]
        exact hxyA.reachable
      rw [hpart]
    · have hpart : partitionBlock σ x = partitionBlock σ y := by
        apply Subtype.ext
        change σ.part x = σ.part y
        rw [← hB, graphComponentPartition_part_eq_iff]
        exact hxyB.reachable
      exact (partition_blocks_adj ρ σ x).reachable.trans
        (by simpa only [hpart] using
          (partition_blocks_adj ρ σ y).reachable.symm)
  let rec walkReach {x y : Fin r} (p : (A ⊔ B).Walk x y) :
      (partitionIncidenceGraph ρ σ).Reachable
        (Sum.inl (partitionBlock ρ x))
        (Sum.inl (partitionBlock ρ y)) :=
    match p with
    | .nil => SimpleGraph.Reachable.refl _
    | .cons h p => (edgeReach h).trans (walkReach p)
  exact hxy.elim walkReach

/-- If `A` and `B` have component partitions `ρ` and `σ`, their union is
connected exactly when the bipartite incidence graph of `(ρ,σ)` is
connected. -/
theorem partitionPairConnected_iff_union_connected {r : ℕ}
    (ρ σ : LabelPartition r) (A B : SimpleGraph (Fin r))
    (hA : graphComponentPartition A = ρ)
    (hB : graphComponentPartition B = σ) :
    PartitionPairConnected ρ σ ↔ (A ⊔ B).Connected := by
  constructor
  · intro hconn
    unfold PartitionPairConnected at hconn
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
    obtain ⟨u, hu⟩ := hconn
    let x := incidenceVertexRepresentative ρ σ u
    refine ⟨x, fun y ↦ ?_⟩
    let v : ↑ρ.parts ⊕ ↑σ.parts := Sum.inl (partitionBlock ρ y)
    exact (incidenceReachable_representatives_reachable_union ρ σ A B hA hB
        (hu v)).trans
      ((graph_reachable_of_same_partition_block A ρ hA (partitionBlock ρ y)
        (incidenceVertexRepresentative_mem ρ σ v)
        (partitionBlock_mem ρ y)).mono le_sup_left)
  · intro hconn
    unfold PartitionPairConnected
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
    obtain ⟨x, hx⟩ := hconn
    refine ⟨Sum.inl (partitionBlock ρ x), ?_⟩
    intro u
    let y := incidenceVertexRepresentative ρ σ u
    have hbase := unionReachable_imp_incidenceReachable ρ σ A B hA hB (hx y)
    cases u with
    | inl U =>
        have hyU := incidenceVertexRepresentative_mem ρ σ (Sum.inl U)
        have heq : partitionBlock ρ y = U :=
          partitionBlock_eq_of_mem ρ y U hyU
        simpa only [heq] using hbase
    | inr U =>
        have hyU := incidenceVertexRepresentative_mem ρ σ (Sum.inr U)
        have heq : partitionBlock σ y = U :=
          partitionBlock_eq_of_mem σ y U hyU
        exact hbase.trans (by simpa only [heq] using
          (partition_blocks_adj ρ σ y).reachable)

theorem prod_ursell_eq_sum_restrictedComponentFamily
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (P : TypePartition V) :
    (∏ B : ↑P.parts,
        ((ursellCoefficient (H.induce (B.1 : Set V)) : ℤ) : ℝ)) =
      ∑ F : RestrictedComponentFamily P H,
        ∏ B : ↑P.parts,
          (((-1 : ℤ) ^ (F B).1.1.edgeFinset.card : ℤ) : ℝ) := by
  classical
  simp_rw [← sum_connectedSubgraphOf_eq_ursell, Int.cast_sum]
  let w : (B : ↑P.parts) →
      ConnectedSubgraphOf (H.induce (B.1 : Set V)) → ℝ := fun B G ↦
    (((-1 : ℤ) ^ G.1.1.edgeFinset.card : ℤ) : ℝ)
  have hprod := Fintype.prod_sum w
  rw [hprod]

noncomputable def restrictedDataGraph
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (d : Σ P : TypePartition V, RestrictedComponentFamily P H) :
    SimpleGraph V :=
  glueComponentGraphs d.1 (fun B ↦ (d.2 B).1)

noncomputable def restrictedDataSign
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (d : Σ P : TypePartition V, RestrictedComponentFamily P H) : ℝ :=
  ∏ B : ↑d.1.parts,
    (((-1 : ℤ) ^ (d.2 B).1.1.edgeFinset.card : ℤ) : ℝ)

theorem restrictedDataGraph_componentPartition
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    (d : Σ P : TypePartition V, RestrictedComponentFamily P H) :
    graphComponentPartition (restrictedDataGraph d) = d.1 := by
  exact graphComponentPartition_glueComponentGraphs d.1
    (fun B ↦ (d.2 B).1)

theorem restrictedDataGraph_eq_equivSubgraph
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (d : Σ P : TypePartition V, RestrictedComponentFamily P H) :
    restrictedDataGraph d = (restrictedComponentFamilyEquivSubgraph H d).1 := by
  rfl

/-- Expanding both Möbius weights turns a connected pair of partitions into
a pair of spanning subgraphs whose union is connected. -/
theorem connectedKernelMobiusSum_eq_coloredSubgraphSum {r : ℕ}
    {W₁ W₂ : Type*} (f : Fin r → W₁) (g : Fin r → W₂) :
    (∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        if PartitionPairConnected ρ σ then
          (if ρ ≤ functionKernelPartition f then (partitionMobius ρ : ℝ) else 0) *
            (if σ ≤ functionKernelPartition g then (partitionMobius σ : ℝ) else 0)
        else 0) =
      ∑ A : SubgraphOf (functionEqualityGraph f),
        ∑ B : SubgraphOf (functionEqualityGraph g),
          if (A.1 ⊔ B.1).Connected then
            (((-1 : ℤ) ^ A.1.edgeFinset.card : ℤ) : ℝ) *
              (((-1 : ℤ) ^ B.1.edgeFinset.card : ℤ) : ℝ)
          else 0 := by
  classical
  simp_rw [partitionMobius_kernelIndicator_eq_prod_ursell]
  let H := functionEqualityGraph f
  let J := functionEqualityGraph g
  have hdata :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          if PartitionPairConnected ρ σ then
            (∏ C : ↑ρ.parts,
              ((ursellCoefficient (H.induce (C.1 : Set (Fin r))) : ℤ) : ℝ)) *
            (∏ C : ↑σ.parts,
              ((ursellCoefficient (J.induce (C.1 : Set (Fin r))) : ℤ) : ℝ))
          else 0) =
        ∑ d : (Σ P : TypePartition (Fin r), RestrictedComponentFamily P H),
          ∑ e : (Σ P : TypePartition (Fin r), RestrictedComponentFamily P J),
            if PartitionPairConnected d.1 e.1 then
              restrictedDataSign d * restrictedDataSign e else 0 := by
    simp only [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hc : PartitionPairConnected ρ σ
    · rw [if_pos hc, prod_ursell_eq_sum_restrictedComponentFamily,
        prod_ursell_eq_sum_restrictedComponentFamily, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro G hG
      simp [hc, restrictedDataSign]
    · rw [if_neg hc]
      symm
      apply Finset.sum_eq_zero
      intro F hF
      apply Finset.sum_eq_zero
      intro G hG
      simp [hc]
  rw [hdata]
  let eH := restrictedComponentFamilyEquivSubgraph H
  let eJ := restrictedComponentFamilyEquivSubgraph J
  calc
    (∑ d : (Σ P : TypePartition (Fin r), RestrictedComponentFamily P H),
        ∑ e : (Σ P : TypePartition (Fin r), RestrictedComponentFamily P J),
          if PartitionPairConnected d.1 e.1 then
            restrictedDataSign d * restrictedDataSign e else 0) =
      ∑ A : SubgraphOf H,
        ∑ B : SubgraphOf J,
          if (A.1 ⊔ B.1).Connected then
            (((-1 : ℤ) ^ A.1.edgeFinset.card : ℤ) : ℝ) *
              (((-1 : ℤ) ^ B.1.edgeFinset.card : ℤ) : ℝ)
          else 0 := by
      apply Fintype.sum_equiv eH
      intro d
      apply Fintype.sum_equiv eJ
      intro e
      have hconn := partitionPairConnected_iff_union_connected d.1 e.1
        (restrictedDataGraph d) (restrictedDataGraph e)
        (restrictedDataGraph_componentPartition d)
        (restrictedDataGraph_componentPartition e)
      rw [restrictedDataGraph_eq_equivSubgraph H,
        restrictedDataGraph_eq_equivSubgraph J] at hconn
      by_cases hc : PartitionPairConnected d.1 e.1
      · rw [if_pos hc, if_pos (hconn.mp hc)]
        unfold restrictedDataSign
        rw [← Int.cast_prod, ← Int.cast_prod]
        have hd := (graphSign_glueComponentGraphs d.1
          (fun B ↦ (d.2 B).1)).symm
        have he := (graphSign_glueComponentGraphs e.1
          (fun B ↦ (e.2 B).1)).symm
        simp_rw [SimpleGraph.edgeFinset_card,
          ← Nat.card_eq_fintype_card] at hd he ⊢
        have hdR := congrArg (fun z : ℤ ↦ (z : ℝ)) hd
        have heR := congrArg (fun z : ℤ ↦ (z : ℝ)) he
        exact (congrArg₂ (· * ·) hdR heR).trans (by rfl)
      · rw [if_neg hc, if_neg (fun hh ↦ hc (hconn.mpr hh))]
    _ = _ := by rfl

/-! ## Cancellation of the two edge colours -/

noncomputable local instance connectedPartitionEdgeLinearOrder
    {V : Type*} [Fintype V] : LinearOrder (Sym2 V) := by
  let e : Sym2 V ≃ Fin (Fintype.card (Sym2 V)) := Fintype.equivFin _
  exact LinearOrder.lift' e e.injective

abbrev ColoredSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (H J : SimpleGraph V) := SubgraphOf H × SubgraphOf J

def ColoredSubgraph.Ambiguous {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J) : Prop :=
  (c.2.1.edgeFinset ∩ H.edgeFinset).Nonempty

noncomputable def ColoredSubgraph.ambiguousEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : Sym2 V :=
  (c.2.1.edgeFinset ∩ H.edgeFinset).min' hc

theorem ColoredSubgraph.ambiguousEdge_mem_second
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : c.ambiguousEdge hc ∈ c.2.1.edgeFinset := by
  exact Finset.mem_of_mem_inter_left (Finset.min'_mem _ _)

theorem ColoredSubgraph.ambiguousEdge_mem_firstAmbient
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : c.ambiguousEdge hc ∈ H.edgeSet := by
  rw [← SimpleGraph.mem_edgeFinset]
  exact Finset.mem_of_mem_inter_right (Finset.min'_mem _ _)

theorem ColoredSubgraph.ambiguousEdge_not_isDiag
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : ¬(c.ambiguousEdge hc).IsDiag :=
  H.not_isDiag_of_mem_edgeSet (c.ambiguousEdge_mem_firstAmbient hc)

noncomputable def ColoredSubgraph.toggleAmbiguous
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : ColoredSubgraph H J :=
  (⟨toggleEdgeGraph c.1.1 (c.ambiguousEdge hc),
      toggleEdgeGraph_le (c.ambiguousEdge_not_isDiag hc) c.1.2
        (c.ambiguousEdge_mem_firstAmbient hc)⟩, c.2)

theorem ColoredSubgraph.toggleAmbiguous_union
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) :
    (c.toggleAmbiguous hc).1.1 ⊔ (c.toggleAmbiguous hc).2.1 = c.1.1 ⊔ c.2.1 := by
  classical
  change toggleEdgeGraph c.1.1 (c.ambiguousEdge hc) ⊔ c.2.1 =
    c.1.1 ⊔ c.2.1
  ext x y
  simp only [SimpleGraph.sup_adj]
  simp [toggleEdgeGraph]
  simp only [Set.mem_symmDiff, Set.mem_singleton_iff,
    SimpleGraph.mem_edgeSet]
  have heB := c.ambiguousEdge_mem_second hc
  have heBset : c.ambiguousEdge hc ∈ c.2.1.edgeSet := by
    simpa only [SimpleGraph.mem_edgeFinset] using heB
  by_cases he : s(x, y) = c.ambiguousEdge hc
  · have hxyB : c.2.1.Adj x y := by
      rw [← SimpleGraph.mem_edgeSet, he]
      exact heBset
    simp [he, hxyB]
  · aesop

theorem ColoredSubgraph.toggleAmbiguous_ambiguous
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) : (c.toggleAmbiguous hc).Ambiguous := hc

theorem ColoredSubgraph.ambiguousEdge_toggle
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) :
    (c.toggleAmbiguous hc).ambiguousEdge (c.toggleAmbiguous_ambiguous hc) =
      c.ambiguousEdge hc := by
  rfl

theorem ColoredSubgraph.toggleAmbiguous_involution
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) :
    (c.toggleAmbiguous hc).toggleAmbiguous
      (c.toggleAmbiguous_ambiguous hc) = c := by
  apply Prod.ext
  · apply Subtype.ext
    change toggleEdgeGraph
      (toggleEdgeGraph c.1.1 (c.ambiguousEdge hc))
        ((c.toggleAmbiguous hc).ambiguousEdge
          (c.toggleAmbiguous_ambiguous hc)) = c.1.1
    rw [ambiguousEdge_toggle]
    exact toggleEdgeGraph_toggleEdgeGraph _ _
      (c.ambiguousEdge_not_isDiag hc)
  · rfl

noncomputable def coloredSubgraphSign
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J) : ℝ :=
  (((-1 : ℤ) ^ c.1.1.edgeFinset.card : ℤ) : ℝ) *
    (((-1 : ℤ) ^ c.2.1.edgeFinset.card : ℤ) : ℝ)

theorem coloredSubgraphSign_add_toggleAmbiguous
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : c.Ambiguous) :
    coloredSubgraphSign c + coloredSubgraphSign (c.toggleAmbiguous hc) = 0 := by
  unfold coloredSubgraphSign
  have hcancel := neg_one_pow_card_add_toggle c.1.1 (c.ambiguousEdge hc)
    (c.ambiguousEdge_not_isDiag hc)
  have hcancelR := congrArg (fun z : ℤ ↦ (z : ℝ)) hcancel
  push_cast at hcancelR
  simp_rw [SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card] at hcancelR ⊢
  push_cast
  change
    (-1 : ℝ) ^ Nat.card c.1.1.edgeSet *
          (-1 : ℝ) ^ Nat.card c.2.1.edgeSet +
        (-1 : ℝ) ^ Nat.card
            (toggleEdgeGraph c.1.1 (c.ambiguousEdge hc)).edgeSet *
          (-1 : ℝ) ^ Nat.card c.2.1.edgeSet = 0
  linear_combination
    ((-1 : ℝ) ^ Nat.card c.2.1.edgeSet) * hcancelR

theorem coloredSubgraphSign_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J) :
    coloredSubgraphSign c ≠ 0 := by
  unfold coloredSubgraphSign
  norm_num

/-- All coloured pairs in which the second colour uses an edge also
available to the first cancel by toggling that edge in the first colour. -/
theorem ambiguousColoredSubgraphSum_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (H J : SimpleGraph V) :
    (∑ c : ColoredSubgraph H J,
      if (c.1.1 ⊔ c.2.1).Connected ∧ c.Ambiguous then
        coloredSubgraphSign c else 0) = 0 := by
  classical
  let s := (Finset.univ : Finset (ColoredSubgraph H J)).filter
    (fun c ↦ (c.1.1 ⊔ c.2.1).Connected ∧ c.Ambiguous)
  rw [← Finset.sum_filter]
  change ∑ c ∈ s, coloredSubgraphSign c = 0
  apply Finset.sum_involution
    (fun c hc ↦ c.toggleAmbiguous (Finset.mem_filter.mp hc).2.2)
  · intro c hc
    exact coloredSubgraphSign_add_toggleAmbiguous c _
  · intro c hc hne
    exact toggleEdgeGraph_ne c.1.1 _
      (c.ambiguousEdge_not_isDiag (Finset.mem_filter.mp hc).2.2) ∘
        congrArg (fun z : ColoredSubgraph H J ↦ z.1.1)
  · intro c hc
    exact c.toggleAmbiguous_involution (Finset.mem_filter.mp hc).2.2
  · intro c hc
    rw [Finset.mem_filter]
    have hdata := (Finset.mem_filter.mp hc).2
    exact ⟨Finset.mem_univ _, by
      rw [c.toggleAmbiguous_union hdata.2]
      exact ⟨hdata.1, c.toggleAmbiguous_ambiguous hdata.2⟩⟩

abbrev CanonicalColoredSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (H J : SimpleGraph V) := {c : ColoredSubgraph H J // ¬c.Ambiguous}

noncomputable def canonicalColoredSubgraphEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (H J : SimpleGraph V) :
    CanonicalColoredSubgraph H J ≃ SubgraphOf (H ⊔ J) where
  toFun c := ⟨c.1.1.1 ⊔ c.1.2.1,
    sup_le (c.1.1.2.trans le_sup_left) (c.1.2.2.trans le_sup_right)⟩
  invFun G := ⟨(⟨G.1 ⊓ H, inf_le_right⟩, ⟨G.1 \ H, by
    intro x y hxy
    have hsup := G.2 hxy.1
    exact hsup.resolve_left hxy.2⟩), by
      intro hnon
      obtain ⟨e, he⟩ := hnon
      have heB := Finset.mem_of_mem_inter_left he
      have heH := Finset.mem_of_mem_inter_right he
      have heBset : e ∈ (G.1 \ H).edgeSet := by
        simpa only [SimpleGraph.mem_edgeFinset] using heB
      have heHset : e ∈ H.edgeSet := by
        simpa only [SimpleGraph.mem_edgeFinset] using heH
      rw [SimpleGraph.edgeSet_sdiff, Set.mem_diff] at heBset
      exact heBset.2 heHset⟩
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply SimpleGraph.ext
      funext x y
      apply propext
      simp only [SimpleGraph.sup_adj, SimpleGraph.inf_adj]
      constructor
      · rintro ⟨hxy, hH⟩
        exact hxy.elim id fun hB ↦ (c.2 (by
          rw [ColoredSubgraph.Ambiguous, Finset.nonempty_iff_ne_empty]
          intro he
          have hempty : c.1.2.1.edgeFinset ∩ H.edgeFinset = ∅ := he
          have heB : s(x, y) ∈ c.1.2.1.edgeFinset := by
            rwa [SimpleGraph.mem_edgeFinset]
          have heH : s(x, y) ∈ H.edgeFinset := by
            rwa [SimpleGraph.mem_edgeFinset]
          have : s(x, y) ∈ c.1.2.1.edgeFinset ∩ H.edgeFinset :=
            Finset.mem_inter.mpr ⟨heB, heH⟩
          rw [hempty] at this
          exact Finset.notMem_empty _ this)).elim
      · intro hA
        exact ⟨Or.inl hA, c.1.1.2 hA⟩
    · apply Subtype.ext
      apply SimpleGraph.ext
      funext x y
      apply propext
      simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
      constructor
      · rintro ⟨hxy, hnH⟩
        exact hxy.elim (fun hA ↦ (hnH (c.1.1.2 hA)).elim) id
      · intro hB
        refine ⟨Or.inr hB, ?_⟩
        intro hH
        apply c.2
        rw [ColoredSubgraph.Ambiguous]
        exact ⟨s(x, y), Finset.mem_inter.mpr ⟨by
          rwa [SimpleGraph.mem_edgeFinset], by
          rwa [SimpleGraph.mem_edgeFinset]⟩⟩
  right_inv G := by
    apply Subtype.ext
    apply SimpleGraph.ext
    funext x y
    apply propext
    simp only [SimpleGraph.sup_adj, SimpleGraph.inf_adj,
      SimpleGraph.sdiff_adj]
    constructor
    · rintro hxy
      exact hxy.elim (fun h ↦ h.1) (fun h ↦ h.1)
    · intro hG
      by_cases hH : H.Adj x y
      · exact Or.inl ⟨hG, hH⟩
      · exact Or.inr ⟨hG, hH⟩

theorem coloredSubgraphSign_eq_unionSign_of_not_ambiguous
    {V : Type*} [Fintype V] [DecidableEq V]
    {H J : SimpleGraph V} (c : ColoredSubgraph H J)
    (hc : ¬c.Ambiguous) :
    coloredSubgraphSign c =
      (((-1 : ℤ) ^ (c.1.1 ⊔ c.2.1).edgeFinset.card : ℤ) : ℝ) := by
  classical
  have hdisj : Disjoint c.1.1.edgeFinset c.2.1.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heA heB
    apply hc
    rw [ColoredSubgraph.Ambiguous]
    exact ⟨e, Finset.mem_inter.mpr
      ⟨heB, SimpleGraph.edgeFinset_mono c.1.2 heA⟩⟩
  unfold coloredSubgraphSign
  rw [SimpleGraph.edgeFinset_sup,
    Finset.card_union_of_disjoint hdisj, pow_add]
  push_cast
  ring

theorem subgraphConnectedSignSum_eq_ursell
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    (∑ G : SubgraphOf H,
      if G.1.Connected then
        (((-1 : ℤ) ^ G.1.edgeFinset.card : ℤ) : ℝ) else 0) =
      ((ursellCoefficient H : ℤ) : ℝ) := by
  classical
  letI := connectedSubgraphOfFintype H
  let e : {G : SubgraphOf H // G.1.Connected} ≃ ConnectedSubgraphOf H := {
    toFun := fun G ↦ ⟨⟨G.1.1, G.2⟩, G.1.2⟩
    invFun := fun G ↦ ⟨⟨G.1.1, G.2⟩, G.1.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ G : {G : SubgraphOf H // G.1.Connected},
        (((-1 : ℤ) ^ G.1.1.edgeFinset.card : ℤ) : ℝ) := by
      rw [← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter]
      rw [Finset.subtype_univ]
    _ = ∑ G : ConnectedSubgraphOf H,
        (((-1 : ℤ) ^ G.1.1.edgeFinset.card : ℤ) : ℝ) := by
      apply Fintype.sum_equiv e
      intro G
      rfl
    _ = _ := by
      rw [← Int.cast_sum]
      have hurs := sum_connectedSubgraphOf_eq_ursell H
      simp_rw [SimpleGraph.edgeFinset_card,
        ← Nat.card_eq_fintype_card] at hurs ⊢
      exact congrArg (fun z : ℤ ↦ (z : ℝ)) hurs

/-- Two independently coloured alternating subgraph sums reduce exactly to
the ordinary connected-subgraph sum of the union graph. -/
theorem coloredSubgraphConnectedSum_eq_ursell
    {V : Type*} [Fintype V] [DecidableEq V] (H J : SimpleGraph V) :
    (∑ A : SubgraphOf H,
      ∑ B : SubgraphOf J,
        if (A.1 ⊔ B.1).Connected then
          (((-1 : ℤ) ^ A.1.edgeFinset.card : ℤ) : ℝ) *
            (((-1 : ℤ) ^ B.1.edgeFinset.card : ℤ) : ℝ)
        else 0) =
      ((ursellCoefficient (H ⊔ J) : ℤ) : ℝ) := by
  classical
  change (∑ A : SubgraphOf H,
    ∑ B : SubgraphOf J,
      if (A.1 ⊔ B.1).Connected then coloredSubgraphSign (A, B) else 0) = _
  rw [← Fintype.sum_prod_type (fun c : ColoredSubgraph H J ↦
    if (c.1.1 ⊔ c.2.1).Connected then coloredSubgraphSign c else 0)]
  change (∑ c : ColoredSubgraph H J,
    if (c.1.1 ⊔ c.2.1).Connected then coloredSubgraphSign c else 0) = _
  have hsplit :
      (∑ c : ColoredSubgraph H J,
        if (c.1.1 ⊔ c.2.1).Connected then coloredSubgraphSign c else 0) =
      (∑ c : ColoredSubgraph H J,
        if (c.1.1 ⊔ c.2.1).Connected ∧ ¬c.Ambiguous then
          coloredSubgraphSign c else 0) +
      ∑ c : ColoredSubgraph H J,
        if (c.1.1 ⊔ c.2.1).Connected ∧ c.Ambiguous then
          coloredSubgraphSign c else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases hconn : (c.1.1 ⊔ c.2.1).Connected <;>
      by_cases hamb : c.Ambiguous <;> simp [hconn, hamb]
  rw [hsplit, ambiguousColoredSubgraphSum_eq_zero, add_zero]
  calc
    (∑ c : ColoredSubgraph H J,
        if (c.1.1 ⊔ c.2.1).Connected ∧ ¬c.Ambiguous then
          coloredSubgraphSign c else 0) =
      ∑ c : CanonicalColoredSubgraph H J,
        if (c.1.1.1 ⊔ c.1.2.1).Connected then coloredSubgraphSign c.1 else 0 := by
      trans ∑ c : ColoredSubgraph H J,
        if ¬c.Ambiguous then
          (if (c.1.1 ⊔ c.2.1).Connected then coloredSubgraphSign c else 0)
        else 0
      · apply Finset.sum_congr rfl
        intro c hc
        by_cases hconn : (c.1.1 ⊔ c.2.1).Connected <;>
          by_cases hamb : c.Ambiguous <;> simp [hconn, hamb]
      · rw [← Finset.sum_filter]
        rw [← Finset.sum_subtype_eq_sum_filter]
        rw [Finset.subtype_univ]
    _ = ∑ G : SubgraphOf (H ⊔ J),
        if G.1.Connected then
          (((-1 : ℤ) ^ G.1.edgeFinset.card : ℤ) : ℝ) else 0 := by
      apply Fintype.sum_equiv (canonicalColoredSubgraphEquiv H J)
      intro c
      by_cases hconn : (c.1.1.1 ⊔ c.1.2.1).Connected
      · rw [if_pos hconn, if_pos]
        · simpa only [SimpleGraph.edgeFinset_card,
            ← Nat.card_eq_fintype_card] using
            coloredSubgraphSign_eq_unionSign_of_not_ambiguous c.1 c.2
        · exact hconn
      · rw [if_neg hconn, if_neg]
        exact hconn
    _ = _ := subgraphConnectedSignSum_eq_ursell (H ⊔ J)

theorem connectedKernelMobiusSum_eq_ursellUnion {r : ℕ}
    {W₁ W₂ : Type*} (f : Fin r → W₁) (g : Fin r → W₂) :
    (∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        if PartitionPairConnected ρ σ then
          (if ρ ≤ functionKernelPartition f then (partitionMobius ρ : ℝ) else 0) *
            (if σ ≤ functionKernelPartition g then (partitionMobius σ : ℝ) else 0)
        else 0) =
      ((ursellCoefficient (functionEqualityGraph f ⊔ functionEqualityGraph g) : ℤ) : ℝ) := by
  rw [connectedKernelMobiusSum_eq_coloredSubgraphSum,
    coloredSubgraphConnectedSum_eq_ursell]

theorem functionEqualityGraph_sup_eq_matchingTupleGraph {n r : ℕ}
    (f g : Fin r → Fin n) :
    functionEqualityGraph f ⊔ functionEqualityGraph g =
      tupleRelationGraph matchingCellIncompatible
        matchingCellIncompatible_symmetric (fun l ↦ (f l, g l)) := by
  ext x y
  simp only [SimpleGraph.sup_adj, functionEqualityGraph_adj,
    tupleRelationGraph_adj, matchingCellIncompatible]
  tauto

theorem connectedPartitionPointwiseKernelSum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (f g : Fin r → Fin n) :
    (∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        if PartitionPairConnected ρ σ then
          (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
            (if ρ ≤ functionKernelPartition f ∧
                σ ≤ functionKernelPartition g then
              ∏ l, E (f l) (g l) else 0)
        else 0) =
      ((ursellCoefficient
        (tupleRelationGraph matchingCellIncompatible
          matchingCellIncompatible_symmetric (fun l ↦ (f l, g l))) : ℤ) : ℝ) *
        ∏ l, E (f l) (g l) := by
  let W : ℝ := ∏ l, E (f l) (g l)
  have hfactor :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          if PartitionPairConnected ρ σ then
            (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
              (if ρ ≤ functionKernelPartition f ∧
                  σ ≤ functionKernelPartition g then W else 0)
          else 0) =
        (∑ ρ : LabelPartition r,
          ∑ σ : LabelPartition r,
            if PartitionPairConnected ρ σ then
              (if ρ ≤ functionKernelPartition f then
                (partitionMobius ρ : ℝ) else 0) *
              (if σ ≤ functionKernelPartition g then
                (partitionMobius σ : ℝ) else 0)
            else 0) * W := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hc : PartitionPairConnected ρ σ <;>
      by_cases hρk : ρ ≤ functionKernelPartition f <;>
      by_cases hσk : σ ≤ functionKernelPartition g <;>
      simp [hc, hρk, hσk]
  change _ = _ * W
  rw [hfactor, connectedKernelMobiusSum_eq_ursellUnion,
    functionEqualityGraph_sup_eq_matchingTupleGraph]

/-- The numerator of the paper's connected pair-of-partitions coefficient
is exactly the ordered hard-core connected activity. -/
theorem connectedPartitionNumerator_eq_connectedActivity {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        if PartitionPairConnected ρ σ then
          (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
            partitionContraction E ρ σ
        else 0) =
      connectedActivity matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E 1) r := by
  classical
  simp_rw [partitionContraction_eq_kernelIndicator_sum, Finset.mul_sum]
  have hswap :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          ∑ f : Fin r → Fin n,
            ∑ g : Fin r → Fin n,
              if PartitionPairConnected ρ σ then
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l) else 0)
              else 0) =
        ∑ f : Fin r → Fin n,
          ∑ g : Fin r → Fin n,
            ∑ ρ : LabelPartition r,
              ∑ σ : LabelPartition r,
                if PartitionPairConnected ρ σ then
                  (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                    (if ρ ≤ functionKernelPartition f ∧
                        σ ≤ functionKernelPartition g then
                      ∏ l, E (f l) (g l) else 0)
                else 0 := by
    calc
      _ = ∑ ρ : LabelPartition r,
          ∑ f : Fin r → Fin n,
            ∑ σ : LabelPartition r,
              ∑ g : Fin r → Fin n,
                if PartitionPairConnected ρ σ then
                  (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                    (if ρ ≤ functionKernelPartition f ∧
                        σ ≤ functionKernelPartition g then
                      ∏ l, E (f l) (g l) else 0)
                else 0 := by
            apply Finset.sum_congr rfl
            intro ρ hρ
            exact Finset.sum_comm
      _ = ∑ f : Fin r → Fin n,
          ∑ ρ : LabelPartition r,
            ∑ σ : LabelPartition r,
              ∑ g : Fin r → Fin n,
                if PartitionPairConnected ρ σ then
                  (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                    (if ρ ≤ functionKernelPartition f ∧
                        σ ≤ functionKernelPartition g then
                      ∏ l, E (f l) (g l) else 0)
                else 0 := Finset.sum_comm
      _ = ∑ f : Fin r → Fin n,
          ∑ ρ : LabelPartition r,
            ∑ g : Fin r → Fin n,
              ∑ σ : LabelPartition r,
                if PartitionPairConnected ρ σ then
                  (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                    (if ρ ≤ functionKernelPartition f ∧
                        σ ≤ functionKernelPartition g then
                      ∏ l, E (f l) (g l) else 0)
                else 0 := by
            apply Finset.sum_congr rfl
            intro f hf
            apply Finset.sum_congr rfl
            intro ρ hρ
            exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f hf
        exact Finset.sum_comm
  have hexpand :
      (∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          if PartitionPairConnected ρ σ then
            ∑ f : Fin r → Fin n,
              ∑ g : Fin r → Fin n,
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l) else 0)
          else 0) =
      ∑ ρ : LabelPartition r,
        ∑ σ : LabelPartition r,
          ∑ f : Fin r → Fin n,
            ∑ g : Fin r → Fin n,
              if PartitionPairConnected ρ σ then
                (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                  (if ρ ≤ functionKernelPartition f ∧
                      σ ≤ functionKernelPartition g then
                    ∏ l, E (f l) (g l) else 0)
              else 0 := by
    apply Finset.sum_congr rfl
    intro ρ hρ
    apply Finset.sum_congr rfl
    intro σ hσ
    by_cases hc : PartitionPairConnected ρ σ <;> simp [hc]
  refine hexpand.trans ?_
  rw [hswap]
  simp_rw [connectedPartitionPointwiseKernelSum]
  let ex := Equiv.arrowProdEquivProdArrow (Fin r)
    (fun _ ↦ Fin n) (fun _ ↦ Fin n)
  unfold connectedActivity connectedActivityOnType matchingCellActivity
  calc
    (∑ f : Fin r → Fin n,
        ∑ g : Fin r → Fin n,
          ((ursellCoefficient
            (tupleRelationGraph matchingCellIncompatible
              matchingCellIncompatible_symmetric (fun l ↦ (f l, g l))) : ℤ) : ℝ) *
            ∏ l, E (f l) (g l)) =
      ∑ p : (Fin r → Fin n) × (Fin r → Fin n),
        ((ursellCoefficient
          (tupleRelationGraph matchingCellIncompatible
            matchingCellIncompatible_symmetric (fun l ↦ (p.1 l, p.2 l))) : ℤ) : ℝ) *
          ∏ l, E (p.1 l) (p.2 l) :=
      (Fintype.sum_prod_type (fun p :
        (Fin r → Fin n) × (Fin r → Fin n) ↦
          ((ursellCoefficient
            (tupleRelationGraph matchingCellIncompatible
              matchingCellIncompatible_symmetric
                (fun l ↦ (p.1 l, p.2 l))) : ℤ) : ℝ) *
            ∏ l, E (p.1 l) (p.2 l))).symm
    _ = ∑ x : Fin r → MatchingCell n,
        ((ursellCoefficient
          (tupleRelationGraph matchingCellIncompatible
            matchingCellIncompatible_symmetric x) : ℤ) : ℝ) *
          ∏ l, (1 * E (x l).1 (x l).2) := by
      symm
      apply Fintype.sum_equiv ex
      intro x
      simp [ex, Equiv.arrowProdEquivProdArrow]
    _ = _ := by simp

/-- **Connected partition coefficients.**  The hard-core matching cumulant
is exactly the paper's finite sum over incidence-connected pairs of label
partitions, including all factorial normalizations. -/
theorem matchingClusterCoefficient_eq_connectedPartitionCoefficient
    {n r : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    matchingClusterCoefficient E r = connectedPartitionCoefficient E r := by
  unfold matchingClusterCoefficient hardCoreClusterCoefficient
  rw [connectedPartitionCoefficient, connectedPartitionNumerator_eq_connectedActivity]
  ring

/-- Under the two centering identities, the exact matching cumulant may be
restricted to connected pairs having no singleton block on either side. -/
theorem matchingClusterCoefficient_eq_noSingleton_connected_sum
    {n r : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    matchingClusterCoefficient E r =
      (1 / (r.factorial : ℝ)) *
        ∑ ρ : LabelPartition r,
          ∑ σ : LabelPartition r,
            if PartitionPairConnected ρ σ ∧
                NoSingletonBlocks ρ ∧ NoSingletonBlocks σ then
              (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                partitionContraction E ρ σ
            else 0 := by
  rw [matchingClusterCoefficient_eq_connectedPartitionCoefficient,
    connectedPartitionCoefficient_eq_noSingleton_sum E hrow hcol]

/-- A singleton row block annihilates its complete pair summand under the
zero-column-sum identity. -/
theorem partitionPairSummand_eq_zero_of_left_singleton {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hcol : ∀ j, ∑ i, E i j = 0) (ρ σ : LabelPartition r)
    (B : ↑ρ.parts) (hB : B.1.card = 1) :
    (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
        partitionContraction E ρ σ = 0 := by
  rw [partitionContraction_eq_zero_of_left_singleton E hcol ρ σ B hB]
  ring

/-- A singleton column block annihilates its complete pair summand under the
zero-row-sum identity. -/
theorem partitionPairSummand_eq_zero_of_right_singleton {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0) (ρ σ : LabelPartition r)
    (B : ↑σ.parts) (hB : B.1.card = 1) :
    (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
        partitionContraction E ρ σ = 0 := by
  rw [partitionContraction_eq_zero_of_right_singleton E hrow ρ σ B hB]
  ring

end LatinRectangles
