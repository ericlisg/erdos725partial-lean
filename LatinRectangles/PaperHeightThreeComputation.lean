import LatinRectangles.PaperHeightThreeCheck
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Certified finite computation for the height-three appendix

This module proves Ryser's inclusion--exclusion formula for the permanent
and uses its `O(n 2^n)` expression to certify the numerical table in the
paper.  The proof is generic; only the final evaluations are finite.
-/

open scoped BigOperators

namespace LatinRectangles

open Function

section Ryser

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Endofunctions which omit a specified value. -/
def permanentMissingFunctions (j : ι) : Finset (ι → ι) :=
  Finset.univ.filter fun f ↦ ∀ i, f i ≠ j

/-- Ryser's signed subset expression for a square integer matrix.  The
subset records the columns omitted by a function. -/
def permanentRyser (A : Matrix ι ι ℤ) : ℤ :=
  ∑ t ∈ (Finset.univ : Finset ι).powerset,
    (-1 : ℤ) ^ t.card *
      ∏ i : ι, ∑ j ∈ tᶜ, A j i

private theorem inf_missing_eq_piFinset (t : Finset ι) :
    t.inf permanentMissingFunctions =
      Fintype.piFinset (fun _ : ι ↦ tᶜ) := by
  classical
  ext f
  simp only [Finset.mem_inf, permanentMissingFunctions,
    Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_compl]
  constructor
  · intro h a ha
    exact h (f a) ha a rfl
  · intro h j hj a hfa
    exact h a (hfa ▸ hj)

private theorem inf_compl_missing_eq_surjective :
    (Finset.univ : Finset ι).inf
        (fun j ↦ (permanentMissingFunctions j)ᶜ) =
      Finset.univ.filter Surjective := by
  classical
  ext f
  simp only [Finset.mem_inf, Finset.mem_univ, forall_const,
    Finset.mem_compl, permanentMissingFunctions,
    Finset.mem_filter, true_and]
  constructor
  · intro h j
    have hj := h j
    simp only [not_forall] at hj
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, Classical.byContradiction fun hne ↦ hi hne⟩
  · intro h j hmiss
    obtain ⟨i, hi⟩ := h j
    exact hmiss i hi

private theorem sum_surjective_weight_eq_permanent (A : Matrix ι ι ℤ) :
    (∑ f ∈ (Finset.univ : Finset (ι → ι)).filter Surjective,
        ∏ i, A (f i) i) = Matrix.permanent A := by
  classical
  let e : Equiv.Perm ι ↪ (ι → ι) :=
    ⟨fun σ ↦ σ, fun σ τ h ↦ Equiv.ext fun x ↦ congrFun h x⟩
  have hfinset :
      (Finset.univ : Finset (ι → ι)).filter Surjective =
        (Finset.univ : Finset (Equiv.Perm ι)).map e := by
    ext f
    constructor
    · intro hf
      have hsur : Surjective f := (Finset.mem_filter.mp hf).2
      let σ : Equiv.Perm ι := Equiv.ofBijective f hsur.bijective_of_finite
      have hfun : (σ : ι → ι) = f := rfl
      exact Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, hfun⟩
    · intro hf
      obtain ⟨σ, _hσ, rfl⟩ := Finset.mem_map.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  rw [hfinset, Finset.sum_map]
  rfl

/-- Ryser's permanent identity, proved by weighted inclusion--exclusion. -/
theorem permanent_eq_permanentRyser (A : Matrix ι ι ℤ) :
    Matrix.permanent A = permanentRyser A := by
  classical
  have hie := Finset.inclusion_exclusion_sum_inf_compl
    (G := ℤ) (Finset.univ : Finset ι) permanentMissingFunctions
    (fun f : ι → ι ↦ ∏ i, A (f i) i)
  rw [inf_compl_missing_eq_surjective,
    sum_surjective_weight_eq_permanent] at hie
  rw [permanentRyser]
  calc
    Matrix.permanent A =
        ∑ t ∈ (Finset.univ : Finset ι).powerset,
          (-1 : ℤ) ^ t.card •
            ∑ f ∈ t.inf permanentMissingFunctions,
              ∏ i, A (f i) i := hie
    _ = ∑ t ∈ (Finset.univ : Finset ι).powerset,
          (-1 : ℤ) ^ t.card *
            ∏ i : ι, ∑ j ∈ tᶜ, A j i := by
      apply Finset.sum_congr rfl
      intro t _ht
      rw [inf_missing_eq_piFinset]
      simp only [smul_eq_mul]
      congr 1
      exact Finset.sum_prod_piFinset (R := ℤ) tᶜ
        (fun i j ↦ A j i)

end Ryser

/-- The signed, fast-to-evaluate reduced height-three count. -/
def heightThreeReducedCountRyser (n : ℕ) : ℤ :=
  ∑ pi : derangements (Fin n),
    permanentRyser fun i j ↦ (heightThreeForbiddenMatrix pi i j : ℤ)

theorem intCast_heightThreeReducedCount_eq_ryser (n : ℕ) :
    (heightThreeReducedCount n : ℤ) = heightThreeReducedCountRyser n := by
  classical
  rw [heightThreeReducedCount, heightThreeReducedCountRyser]
  push_cast
  apply Finset.sum_congr rfl
  intro pi _hpi
  rw [← permanent_eq_permanentRyser]
  simp [Matrix.permanent]

/-! ## A specialized `O(n 2^n)` evaluator

For the zero--one matrix `A_pi`, the sum down a column over the complement
of an omitted set does not need to inspect every matrix entry.  It is the
size of the complement, minus the possible occurrences of the two forbidden
rows.  The next lemma proves this reduction; the resulting evaluator is the
one used by the compressed kernel certificates below.
-/

/-- The column sum in Ryser's formula, computed from two membership tests. -/
def heightThreeRowSumFast {n : ℕ} (pi : derangements (Fin n))
    (t : Finset (Fin n)) (s : Fin n) : ℤ :=
  (n : ℤ) - (t.card : ℤ) - (if s ∈ t then 0 else 1) -
    (if pi.1.symm s ∈ t then 0 else 1)

theorem heightThreeRowSumFast_eq {n : ℕ}
    (pi : derangements (Fin n)) (t : Finset (Fin n)) (s : Fin n) :
    (∑ c ∈ tᶜ, (heightThreeForbiddenMatrix pi c s : ℤ)) =
      heightThreeRowSumFast pi t s := by
  classical
  have hdistinct : pi.1.symm s ≠ s := by
    intro h
    apply pi.2 s
    exact (congrArg pi.1 h).symm.trans (pi.1.apply_symm_apply s)
  have hpoint (c : Fin n) :
      (heightThreeForbiddenMatrix pi c s : ℤ) =
        1 - (if c = s then 1 else 0) -
          (if c = pi.1.symm s then 1 else 0) := by
    simp only [heightThreeForbiddenMatrix]
    by_cases hcs : c = s
    · subst c
      have hallowed : ¬ (s ≠ s ∧ s ≠ pi.1 s) := by simp
      have hsecond : ¬ s = pi.1.symm s := Ne.symm hdistinct
      rw [if_neg hallowed, Nat.cast_zero, if_pos rfl, if_neg hsecond]
      norm_num
    · by_cases hsp : s = pi.1 c
      · have hcp : c = pi.1.symm s := by
          rw [hsp, pi.1.symm_apply_apply]
        have hallowed : ¬ (s ≠ c ∧ s ≠ pi.1 c) := fun h ↦ h.2 hsp
        rw [if_neg hallowed, Nat.cast_zero, if_neg hcs, if_pos hcp]
        norm_num
      · have hcp : c ≠ pi.1.symm s := by
          intro h
          apply hsp
          rw [h, pi.1.apply_symm_apply]
        have hallowed : s ≠ c ∧ s ≠ pi.1 c := ⟨Ne.symm hcs, hsp⟩
        rw [if_pos hallowed, Nat.cast_one, if_neg hcs, if_neg hcp]
        norm_num
  rw [heightThreeRowSumFast]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [mul_one]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [Finset.card_compl]
  rw [Nat.cast_sub (Finset.card_le_univ t)]
  simp only [Fintype.card_fin, Finset.mem_compl]
  split_ifs <;> norm_num

/-- Ryser specialized to the forbidden matrix, with each column sum evaluated
in constant time after the omitted set's cardinality is known. -/
def permanentHeightThreeRyserFast {n : ℕ}
    (pi : derangements (Fin n)) : ℤ :=
  ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ t.card * ∏ s : Fin n, heightThreeRowSumFast pi t s

theorem permanentHeightThreeRyserFast_eq {n : ℕ}
    (pi : derangements (Fin n)) :
    permanentHeightThreeRyserFast pi =
      permanentRyser (fun c s ↦ (heightThreeForbiddenMatrix pi c s : ℤ)) := by
  classical
  rw [permanentHeightThreeRyserFast, permanentRyser]
  apply Finset.sum_congr rfl
  intro t _ht
  congr 1
  apply Finset.prod_congr rfl
  intro s _hs
  exact (heightThreeRowSumFast_eq pi t s).symm

/-- The reduced height-three count evaluated with the specialized Ryser
formula. -/
def heightThreeReducedCountRyserFast (n : ℕ) : ℤ :=
  ∑ pi : derangements (Fin n), permanentHeightThreeRyserFast pi

theorem heightThreeReducedCountRyserFast_eq (n : ℕ) :
    heightThreeReducedCountRyserFast n = heightThreeReducedCountRyser n := by
  classical
  rw [heightThreeReducedCountRyserFast, heightThreeReducedCountRyser]
  apply Finset.sum_congr rfl
  intro pi _hpi
  exact permanentHeightThreeRyserFast_eq pi

/-! ## Compression by conjugacy class

The forbidden-matrix permanent is invariant under conjugating the
derangement.  We therefore evaluate one canonical representative of each
cycle type and multiply by the size of its conjugacy class.  At `n = 8`
this replaces a sum over `14833` derangements by a sum over seven integer
partitions, making the final certificates small enough for kernel reduction.
-/

/-- Increase the first part of a positive composition, with the empty
composition treated as the unique composition of one. -/
def heightThreeIncrementFirst : List ℕ → List ℕ
  | [] => [1]
  | k :: ks => (k + 1) :: ks

/-- A proof-transparent enumeration of the positive compositions of `n`.
It is used instead of the general `Fintype` for partitions, whose
surjectivity proof contains transports that block kernel evaluation. -/
def heightThreePositiveCompositionLists : (n : ℕ) → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 =>
      (heightThreePositiveCompositionLists n).image heightThreeIncrementFirst ∪
        (heightThreePositiveCompositionLists n).image (1 :: ·)

theorem mem_heightThreePositiveCompositionLists_iff {n : ℕ} {l : List ℕ} :
    l ∈ heightThreePositiveCompositionLists n ↔
      (∀ k ∈ l, 0 < k) ∧ l.sum = n := by
  induction n generalizing l with
  | zero =>
      constructor
      · intro hl
        have : l = [] := by
          simpa [heightThreePositiveCompositionLists] using hl
        subst l
        simp
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp [heightThreePositiveCompositionLists]
        | cons k ks =>
            have hk := hpos k (by simp)
            simp only [List.sum_cons] at hsum
            omega
  | succ n ih =>
      constructor
      · intro hl
        simp only [heightThreePositiveCompositionLists, Finset.mem_union,
          Finset.mem_image] at hl
        rcases hl with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
        · have hm' := ih.mp hm
          cases m with
          | nil =>
              have hn : n = 0 := by simpa using hm'.2.symm
              subst n
              simp [heightThreeIncrementFirst]
          | cons k ks =>
              simp only [heightThreeIncrementFirst, List.sum_cons]
              have hsum' := hm'.2
              simp only [List.sum_cons] at hsum'
              constructor
              · intro a ha
                simp only [List.mem_cons] at ha
                rcases ha with rfl | ha
                · exact Nat.zero_lt_succ k
                · exact hm'.1 a (by simp [ha])
              · omega
        · have hm' := ih.mp hm
          simp only [List.sum_cons, List.forall_mem_cons]
          exact ⟨⟨Nat.zero_lt_one, hm'.1⟩, by omega⟩
      · rintro ⟨hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons k ks =>
            have hk : 0 < k := hpos k (by simp)
            obtain rfl | k := k
            · exact (Nat.not_lt_zero _ hk).elim
            rcases k with _ | k
            · apply Finset.mem_union_right
              apply Finset.mem_image.mpr
              refine ⟨ks, ih.mpr ?_, rfl⟩
              constructor
              · intro a ha
                exact hpos a (by simp [ha])
              · simp only [List.sum_cons] at hsum
                omega
            · apply Finset.mem_union_left
              apply Finset.mem_image.mpr
              refine ⟨(k + 1) :: ks, ih.mpr ?_, ?_⟩
              · constructor
                · intro a ha
                  simp only [List.mem_cons] at ha
                  rcases ha with rfl | ha
                  · omega
                  · exact hpos a (by simp [ha])
                · simp only [List.sum_cons] at hsum ⊢
                  omega
              · simp [heightThreeIncrementFirst]

/-- Canonical sorted lists encoding the integer partitions whose parts are
all at least two.  Keeping the executable representation proof-free avoids
the quotient-level `DecidableEq` for `Multiset` during kernel reduction. -/
def heightThreeDerangementCycleTypes (n : ℕ) : Finset (List ℕ) :=
  ((heightThreePositiveCompositionLists n).image fun l ↦
      l.insertionSort (fun a b : ℕ ↦ a ≤ b)).filter
    (fun l ↦ ∀ k ∈ l, 2 ≤ k)

theorem heightThreeDerangementCycleType_sum {n : ℕ}
    (p : ↥(heightThreeDerangementCycleTypes n)) : p.1.sum = n := by
  have hpImage := (Finset.mem_filter.mp p.2).1
  obtain ⟨l, hl, hlp⟩ := Finset.mem_image.mp hpImage
  have hsum := (mem_heightThreePositiveCompositionLists_iff.mp hl).2
  rw [← hlp]
  exact (List.perm_insertionSort _ l).sum_eq.trans hsum

/-- Turn an executable cycle-type list back into the corresponding
mathematical integer partition. -/
def heightThreeCycleTypePartition {n : ℕ}
    (p : ↥(heightThreeDerangementCycleTypes n)) : n.Partition where
  parts := p.1
  parts_pos := by
    intro k hk
    exact Nat.zero_lt_of_lt ((Finset.mem_filter.mp p.2).2 k
      (by simpa using hk))
  parts_sum := by
    simpa using heightThreeDerangementCycleType_sum p

/-- A structurally recursive canonical ordering of a multiset.  Unlike
`Multiset.sort`, this exposes no well-founded merge-sort recursion to the
kernel evaluator. -/
def heightThreeMultisetInsertionSort (s : Multiset ℕ) : List ℕ :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) fun _ _ h ↦
    ((List.perm_insertionSort (· ≤ ·) _).trans <|
      h.trans (List.perm_insertionSort (· ≤ ·) _).symm).eq_of_sortedLE
        List.sortedLE_insertionSort List.sortedLE_insertionSort

theorem heightThreeMultisetInsertionSort_eq (s : Multiset ℕ) :
    (↑(heightThreeMultisetInsertionSort s) : Multiset ℕ) = s := by
  induction s using Quotient.inductionOn with
  | _ l => exact Quot.sound (List.perm_insertionSort (· ≤ ·) l)

/-- Regard the sorted parts of an integer partition as a composition. -/
def heightThreePartitionComposition {n : ℕ} (p : n.Partition) : Composition n where
  blocks := heightThreeMultisetInsertionSort p.parts
  blocks_pos := by
    intro k hk
    apply p.parts_pos
    rw [← heightThreeMultisetInsertionSort_eq p.parts]
    simpa using hk
  blocks_sum := by
    rw [← Multiset.sum_coe, heightThreeMultisetInsertionSort_eq]
    exact p.parts_sum

/-- A computable permutation with the prescribed cycle type: each block of
the sorted composition is made into a cycle on a consecutive interval. -/
def heightThreeCycleTypeRepresentative {n : ℕ} (p : n.Partition) :
    Equiv.Perm (Fin n) :=
  let c := heightThreePartitionComposition p
  ((List.ofFn (id : Fin n → Fin n)).splitWrtComposition c).map
    List.formPerm |>.prod

theorem cycleType_heightThreeCycleTypeRepresentative {n : ℕ}
    (p : n.Partition) (hp : ∀ k ∈ p.parts, 2 ≤ k) :
    (heightThreeCycleTypeRepresentative p).cycleType = p.parts := by
  classical
  let c := heightThreePartitionComposition p
  let base : List (Fin n) := List.ofFn (id : Fin n → Fin n)
  let blocks : List (List (Fin n)) := base.splitWrtComposition c
  let cycles : List (Equiv.Perm (Fin n)) :=
    blocks.map List.formPerm
  have hbaseLength : base.length = n := by simp [base]
  have hblocksLength : blocks.map List.length = c.blocks := by
    simp only [blocks, List.splitWrtComposition]
    apply List.map_length_splitWrtCompositionAux
    rw [c.blocks_sum, hbaseLength]
  have hblocksFlatten : blocks.flatten = base := by
    simp only [blocks, List.splitWrtComposition]
    apply List.flatten_splitWrtCompositionAux
    rw [c.blocks_sum, hbaseLength]
  have hbaseNodup : base.Nodup := by
    exact List.nodup_ofFn.mpr injective_id
  have hblocksNodup : ∀ b ∈ blocks, b.Nodup := by
    exact (List.nodup_flatten.mp (hblocksFlatten.symm ▸ hbaseNodup)).1
  have hblocksDisjoint : blocks.Pairwise List.Disjoint := by
    exact (List.nodup_flatten.mp (hblocksFlatten.symm ▸ hbaseNodup)).2
  have hblocksTwo (b : List (Fin n)) (hb : b ∈ blocks) : 2 ≤ b.length := by
    apply hp b.length
    have hb' : b.length ∈ c.blocks := by
      rw [← hblocksLength]
      exact List.mem_map_of_mem hb
    have hb'' : b.length ∈ (↑c.blocks : Multiset ℕ) := by simpa using hb'
    rw [show (↑c.blocks : Multiset ℕ) = p.parts by
      exact heightThreeMultisetInsertionSort_eq p.parts] at hb''
    exact hb''
  have hcycles : ∀ σ : Equiv.Perm (Fin n), σ ∈ cycles → σ.IsCycle := by
    intro σ hσ
    simp only [cycles, List.mem_map] at hσ
    obtain ⟨b, hb, rfl⟩ := hσ
    exact List.isCycle_formPerm (hblocksNodup b hb) (hblocksTwo b hb)
  have hpairwise : cycles.Pairwise Equiv.Perm.Disjoint := by
    simp only [cycles, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hblocksDisjoint
    intro a b ha hb hab
    rw [List.formPerm_disjoint_iff (hblocksNodup a ha)
      (hblocksNodup b hb) (hblocksTwo a ha) (hblocksTwo b hb)]
    exact hab
  have hsupport (b : List (Fin n)) (hb : b ∈ blocks) :
      (List.formPerm b).support.card = b.length := by
    rw [List.support_formPerm_of_nodup _ (hblocksNodup b hb)]
    · rw [List.toFinset_card_of_nodup (hblocksNodup b hb)]
    · intro x hx
      have := hblocksTwo b hb
      simp [hx] at this
  change cycles.prod.cycleType = p.parts
  rw [Equiv.Perm.cycleType_eq cycles rfl hcycles hpairwise]
  simp only [cycles, List.map_map]
  have hmap :
      blocks.map
          ((Finset.card ∘ Equiv.Perm.support) ∘ List.formPerm) =
        blocks.map List.length := by
    apply List.map_congr_left
    intro b hb
    exact hsupport b hb
  rw [hmap, hblocksLength]
  simp [c, heightThreePartitionComposition,
    heightThreeMultisetInsertionSort_eq]

theorem heightThreeDerangement_partition_parts {n : ℕ}
    (pi : derangements (Fin n)) :
    pi.1.partition.parts = pi.1.cycleType := by
  have hsupp : pi.1.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, pi.2 x]
  rw [Equiv.Perm.parts_partition, hsupp]
  simp

/-- The cycle type of a derangement, packaged directly as a partition of
`n`.  This avoids transporting `Equiv.Perm.partition` across the definitional
equality `Fintype.card (Fin n) = n` in the executable compression. -/
def heightThreeDerangementNatPartition {n : ℕ}
    (pi : derangements (Fin n)) : n.Partition where
  parts := pi.1.cycleType
  parts_pos := by
    intro k hk
    exact Nat.zero_lt_of_lt (Equiv.Perm.two_le_of_mem_cycleType hk)
  parts_sum := by
    rw [Equiv.Perm.sum_cycleType]
    have hsupp : pi.1.support = Finset.univ := by
      ext x
      simp [Equiv.Perm.mem_support, pi.2 x]
    rw [hsupp, Finset.card_univ, Fintype.card_fin]

/-- The cycle type of a derangement, viewed as a partition with no parts of
size one. -/
def heightThreeDerangementPartition {n : ℕ} (pi : derangements (Fin n)) :
    ↥(heightThreeDerangementCycleTypes n) := by
  let l := pi.1.cycleType.sort (fun a b : ℕ ↦ a ≤ b)
  refine ⟨l, ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_image.mpr
    refine ⟨l, ?_, ?_⟩
    apply mem_heightThreePositiveCompositionLists_iff.mpr
    constructor
    · intro k hk
      have hkcycle : k ∈ pi.1.cycleType :=
        (Multiset.mem_sort (s := pi.1.cycleType)
        (r := fun a b : ℕ ↦ a ≤ b)).mp (by simpa [l] using hk)
      exact Nat.zero_lt_of_lt (Equiv.Perm.two_le_of_mem_cycleType hkcycle)
    · rw [← Multiset.sum_coe, Multiset.sort_eq]
      exact (heightThreeDerangementNatPartition pi).parts_sum
    · have hlSorted : l.SortedLE := by
        dsimp only [l]
        exact (Multiset.pairwise_sort _ _).sortedLE
      exact (List.perm_insertionSort (fun a b : ℕ ↦ a ≤ b) l).eq_of_sortedLE
        List.sortedLE_insertionSort hlSorted
  · intro k hk
    have hkcycle : k ∈ pi.1.cycleType :=
      (Multiset.mem_sort (s := pi.1.cycleType)
      (r := fun a b : ℕ ↦ a ≤ b)).mp (by simpa [l] using hk)
    exact Equiv.Perm.two_le_of_mem_cycleType hkcycle

theorem heightThreeDerangementPartition_coe {n : ℕ}
    (pi : derangements (Fin n)) :
    (↑(heightThreeDerangementPartition pi).1 : Multiset ℕ) =
      pi.1.cycleType := by
  change ↑(pi.1.cycleType.sort (fun a b : ℕ ↦ a ≤ b)) = pi.1.cycleType
  exact Multiset.sort_eq _ _

theorem heightThreeDerangementCycleType_sorted {n : ℕ}
    (p : ↥(heightThreeDerangementCycleTypes n)) :
    p.1.Pairwise (fun a b : ℕ ↦ a ≤ b) := by
  obtain ⟨l, _hl, hlp⟩ := Finset.mem_image.mp (Finset.mem_filter.mp p.2).1
  rw [← hlp]
  exact (List.sortedLE_insertionSort (l := l)).pairwise

theorem heightThreeDerangementPartition_sorted {n : ℕ}
    (pi : derangements (Fin n)) :
    (heightThreeDerangementPartition pi).1.Pairwise (· ≤ ·) := by
  change (pi.1.cycleType.sort (fun a b : ℕ ↦ a ≤ b)).Pairwise
    (fun a b : ℕ ↦ a ≤ b)
  exact Multiset.pairwise_sort _ _

/-- The canonical representative of a derangement cycle type. -/
def heightThreeCycleTypeRepresentativeDerangement {n : ℕ}
    (p : ↥(heightThreeDerangementCycleTypes n)) : derangements (Fin n) := by
  let q := heightThreeCycleTypePartition p
  have hp : ∀ k ∈ q.parts, 2 ≤ k := by
    intro k hk
    exact (Finset.mem_filter.mp p.2).2 k (by simpa [q,
      heightThreeCycleTypePartition] using hk)
  refine ⟨heightThreeCycleTypeRepresentative q, ?_⟩
  have hcard : (heightThreeCycleTypeRepresentative q).support.card = n := by
    rw [← Equiv.Perm.sum_cycleType,
      cycleType_heightThreeCycleTypeRepresentative q hp, q.parts_sum]
  have hsupp : (heightThreeCycleTypeRepresentative q).support = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  intro x
  rw [← Equiv.Perm.mem_support, hsupp]
  exact Finset.mem_univ x

theorem permanent_heightThreeForbiddenMatrix_eq_of_conjugate {n : ℕ}
    (pi tau : derangements (Fin n)) (rho : Equiv.Perm (Fin n))
    (hconj : pi.1 = rho * tau.1 * rho⁻¹) :
    Matrix.permanent
        (fun c s ↦ (heightThreeForbiddenMatrix pi c s : ℤ)) =
      Matrix.permanent
        (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ)) := by
  classical
  have hmatrix :
      (fun c s ↦ (heightThreeForbiddenMatrix pi c s : ℤ)) =
        Matrix.submatrix
          (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ))
          rho.symm rho.symm := by
    ext c s
    simp only [heightThreeForbiddenMatrix, Matrix.submatrix_apply]
    have happly : pi.1 c = rho (tau.1 (rho.symm c)) := by
      rw [hconj]
      simp
    rw [happly]
    by_cases hsc : s = c
    · simp [hsc]
    · have hsc' : rho.symm s ≠ rho.symm c := by
        exact fun h ↦ hsc (rho.symm.injective h)
      by_cases hst : s = rho (tau.1 (rho.symm c))
      · have hst' : rho.symm s = tau.1 (rho.symm c) := by simpa using congrArg rho.symm hst
        simp [hst]
      · have hst' : rho.symm s ≠ tau.1 (rho.symm c) := by
          intro h
          apply hst
          simpa using congrArg rho h
        simp [hsc, hsc', hst, hst']
  rw [hmatrix]
  calc
    Matrix.permanent
        (Matrix.submatrix
          (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ))
          rho.symm rho.symm) =
        Matrix.permanent
          (Matrix.submatrix
            (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ))
            rho.symm id) := by
      convert Matrix.permanent_permute_rows rho.symm
        (Matrix.submatrix
          (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ))
          rho.symm id) using 1
    _ = Matrix.permanent
        (fun c s ↦ (heightThreeForbiddenMatrix tau c s : ℤ)) :=
      Matrix.permanent_permute_cols rho.symm _

theorem permanentHeightThreeRyserFast_eq_of_cycleType_eq {n : ℕ}
    (pi tau : derangements (Fin n)) (hcycle : pi.1.cycleType = tau.1.cycleType) :
    permanentHeightThreeRyserFast pi = permanentHeightThreeRyserFast tau := by
  rw [permanentHeightThreeRyserFast_eq, ← permanent_eq_permanentRyser,
    permanentHeightThreeRyserFast_eq, ← permanent_eq_permanentRyser]
  obtain ⟨rho, hconj⟩ := isConj_iff.1
    (Equiv.Perm.isConj_iff_cycleType_eq.2 hcycle).symm
  exact permanent_heightThreeForbiddenMatrix_eq_of_conjugate pi tau rho hconj.symm

/-- The cardinality of the conjugacy class represented by a partition with
no parts of size one. -/
def heightThreeCycleTypeClassSize {n : ℕ} (p : n.Partition) : ℕ :=
  n.factorial /
    (p.parts.prod * ∏ k ∈ p.parts.toFinset, (p.parts.count k).factorial)

theorem card_heightThreeDerangementPartition_fiber {n : ℕ}
    (p : ↥(heightThreeDerangementCycleTypes n)) :
    ({pi ∈ (Finset.univ : Finset (derangements (Fin n))) |
        heightThreeDerangementPartition pi = p} :
      Finset (derangements (Fin n))).card =
      heightThreeCycleTypeClassSize (heightThreeCycleTypePartition p) := by
  classical
  let q := heightThreeCycleTypePartition p
  let s := {pi ∈ (Finset.univ : Finset (derangements (Fin n))) |
    heightThreeDerangementPartition pi = p}
  let t := {sigma ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) |
    sigma.cycleType = (↑p.1 : Multiset ℕ)}
  have hcard : s.card = t.card := by
    apply Finset.card_bij (fun pi _ ↦ pi.1)
    · intro pi hpi
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      have hg : heightThreeDerangementPartition pi = p := by
        simpa [s] using hpi
      have hpart : (heightThreeDerangementPartition pi).1 = p.1 :=
        congrArg Subtype.val hg
      have := congrArg (fun l : List ℕ ↦ (↑l : Multiset ℕ)) hpart
      calc
        pi.1.cycleType =
            (↑(heightThreeDerangementPartition pi).1 : Multiset ℕ) :=
          (heightThreeDerangementPartition_coe pi).symm
        _ = (↑p.1 : Multiset ℕ) := this
    · intro pi₁ _ pi₂ _ h
      exact Subtype.ext h
    · intro sigma hsigma
      have hcycle : sigma.cycleType = (↑p.1 : Multiset ℕ) := by
        simpa [t] using hsigma
      have hcardSupport : sigma.support.card = n := by
        rw [← Equiv.Perm.sum_cycleType, hcycle, Multiset.sum_coe,
          heightThreeDerangementCycleType_sum p]
      have hsupp : sigma.support = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcardSupport)
      let pi : derangements (Fin n) := ⟨sigma, fun x ↦ by
        rw [← Equiv.Perm.mem_support, hsupp]
        exact Finset.mem_univ x⟩
      have hg : heightThreeDerangementPartition pi = p := by
        apply Subtype.ext
        apply List.Perm.eq_of_pairwise'
          (r := fun a b : ℕ ↦ a ≤ b)
        · exact heightThreeDerangementPartition_sorted pi
        · exact heightThreeDerangementCycleType_sorted p
        · apply Multiset.coe_eq_coe.mp
          rw [heightThreeDerangementPartition_coe pi]
          exact hcycle
      refine ⟨pi, ?_, rfl⟩
      simpa [s] using hg
  rw [hcard]
  change ({sigma | sigma.cycleType = (↑p.1 : Multiset ℕ)} :
    Finset (Equiv.Perm (Fin n))).card = _
  rw [Equiv.Perm.card_of_cycleType]
  have hp : ∀ k ∈ (↑p.1 : Multiset ℕ), 2 ≤ k := by
    intro k hk
    exact (Finset.mem_filter.mp p.2).2 k (by simpa using hk)
  rw [if_pos ⟨by simp [heightThreeDerangementCycleType_sum p], hp⟩]
  simp [heightThreeCycleTypeClassSize, heightThreeCycleTypePartition,
    heightThreeDerangementCycleType_sum p]

/-- The reduced height-three sum grouped by derangement cycle type. -/
def heightThreeReducedCountCycleTypes (n : ℕ) : ℤ :=
  ∑ p : ↥(heightThreeDerangementCycleTypes n),
    (heightThreeCycleTypeClassSize (heightThreeCycleTypePartition p) : ℤ) *
      permanentHeightThreeRyserFast
        (heightThreeCycleTypeRepresentativeDerangement p)

theorem heightThreeReducedCountRyserFast_eq_cycleTypes (n : ℕ) :
    heightThreeReducedCountRyserFast n = heightThreeReducedCountCycleTypes n := by
  classical
  rw [heightThreeReducedCountRyserFast, heightThreeReducedCountCycleTypes]
  calc
    (∑ pi : derangements (Fin n), permanentHeightThreeRyserFast pi) =
        ∑ p : ↥(heightThreeDerangementCycleTypes n),
          ∑ pi ∈ (Finset.univ : Finset (derangements (Fin n))) with
              heightThreeDerangementPartition pi = p,
            permanentHeightThreeRyserFast pi := by
      symm
      exact Finset.sum_fiberwise _ heightThreeDerangementPartition _
    _ = ∑ p : ↥(heightThreeDerangementCycleTypes n),
          (heightThreeCycleTypeClassSize (heightThreeCycleTypePartition p) : ℤ) *
            permanentHeightThreeRyserFast
              (heightThreeCycleTypeRepresentativeDerangement p) := by
      apply Finset.sum_congr rfl
      intro p _hp
      let fiber := {pi ∈ (Finset.univ : Finset (derangements (Fin n))) |
        heightThreeDerangementPartition pi = p}
      have hconstant (pi : derangements (Fin n)) (hpi : pi ∈ fiber) :
          permanentHeightThreeRyserFast pi =
            permanentHeightThreeRyserFast
              (heightThreeCycleTypeRepresentativeDerangement p) := by
        apply permanentHeightThreeRyserFast_eq_of_cycleType_eq
        have hg : heightThreeDerangementPartition pi = p := by
          simpa [fiber] using hpi
        have hpart : (heightThreeDerangementPartition pi).1 = p.1 :=
          congrArg Subtype.val hg
        calc
          pi.1.cycleType =
              (↑(heightThreeDerangementPartition pi).1 : Multiset ℕ) :=
            (heightThreeDerangementPartition_coe pi).symm
          _ = (↑p.1 : Multiset ℕ) :=
            congrArg (fun l : List ℕ ↦ (↑l : Multiset ℕ)) hpart
          _ = (heightThreeCycleTypeRepresentativeDerangement p).1.cycleType := by
            symm
            change (heightThreeCycleTypeRepresentative
              (heightThreeCycleTypePartition p)).cycleType = _
            apply cycleType_heightThreeCycleTypeRepresentative
            intro k hk
            exact (Finset.mem_filter.mp p.2).2 k (by simpa [
              heightThreeCycleTypePartition] using hk)
      change (∑ pi ∈ fiber, permanentHeightThreeRyserFast pi) = _
      calc
        (∑ pi ∈ fiber, permanentHeightThreeRyserFast pi) =
            ∑ _pi ∈ fiber,
              permanentHeightThreeRyserFast
                (heightThreeCycleTypeRepresentativeDerangement p) := by
          apply Finset.sum_congr rfl
          intro pi hpi
          exact hconstant pi hpi
        _ = (fiber.card : ℤ) *
              permanentHeightThreeRyserFast
                (heightThreeCycleTypeRepresentativeDerangement p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by
          rw [show fiber.card = heightThreeCycleTypeClassSize
              (heightThreeCycleTypePartition p) by
            simpa [fiber] using card_heightThreeDerangementPartition_fiber p]

section Certificates

/-!
The following propositions are reduced by Lean's kernel after first grouping
the derangements into conjugacy classes.  The reduced values are exactly the
sum in equation (A.3) of the paper, before multiplication by `n!`.
-/

private theorem heightThreeReducedCountRyserFast_three :
    heightThreeReducedCountRyserFast 3 = 2 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

private theorem heightThreeReducedCountRyserFast_four :
    heightThreeReducedCountRyserFast 4 = 24 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

private theorem heightThreeReducedCountRyserFast_five :
    heightThreeReducedCountRyserFast 5 = 552 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

private theorem heightThreeReducedCountRyserFast_six :
    heightThreeReducedCountRyserFast 6 = 21280 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

private theorem heightThreeReducedCountRyserFast_seven :
    heightThreeReducedCountRyserFast 7 = 1073760 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

set_option maxRecDepth 20000 in
private theorem heightThreeReducedCountRyserFast_eight :
    heightThreeReducedCountRyserFast 8 = 70299264 := by
  rw [heightThreeReducedCountRyserFast_eq_cycleTypes]
  decide +kernel

theorem heightThreeReducedCountRyser_three :
    heightThreeReducedCountRyser 3 = 2 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_three

theorem heightThreeReducedCountRyser_four :
    heightThreeReducedCountRyser 4 = 24 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_four

theorem heightThreeReducedCountRyser_five :
    heightThreeReducedCountRyser 5 = 552 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_five

theorem heightThreeReducedCountRyser_six :
    heightThreeReducedCountRyser 6 = 21280 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_six

theorem heightThreeReducedCountRyser_seven :
    heightThreeReducedCountRyser 7 = 1073760 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_seven

theorem heightThreeReducedCountRyser_eight :
    heightThreeReducedCountRyser 8 = 70299264 := by
  rw [← heightThreeReducedCountRyserFast_eq]
  exact heightThreeReducedCountRyserFast_eight

theorem heightThreeReducedCount_three : heightThreeReducedCount 3 = 2 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 3
  rw [heightThreeReducedCountRyser_three] at h
  exact_mod_cast h

theorem heightThreeReducedCount_four : heightThreeReducedCount 4 = 24 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 4
  rw [heightThreeReducedCountRyser_four] at h
  exact_mod_cast h

theorem heightThreeReducedCount_five : heightThreeReducedCount 5 = 552 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 5
  rw [heightThreeReducedCountRyser_five] at h
  exact_mod_cast h

theorem heightThreeReducedCount_six : heightThreeReducedCount 6 = 21280 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 6
  rw [heightThreeReducedCountRyser_six] at h
  exact_mod_cast h

theorem heightThreeReducedCount_seven : heightThreeReducedCount 7 = 1073760 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 7
  rw [heightThreeReducedCountRyser_seven] at h
  exact_mod_cast h

theorem heightThreeReducedCount_eight : heightThreeReducedCount 8 = 70299264 := by
  have h := intCast_heightThreeReducedCount_eq_ryser 8
  rw [heightThreeReducedCountRyser_eight] at h
  exact_mod_cast h

theorem rectangleCount_three_three : rectangleCount 3 3 = 12 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_three]
  norm_num

theorem rectangleCount_three_four : rectangleCount 3 4 = 576 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_four]
  norm_num

theorem rectangleCount_three_five : rectangleCount 3 5 = 66240 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_five]
  norm_num

theorem rectangleCount_three_six : rectangleCount 3 6 = 15321600 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_six]
  norm_num

theorem rectangleCount_three_seven : rectangleCount 3 7 = 5411750400 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_seven]
  norm_num

theorem rectangleCount_three_eight : rectangleCount 3 8 = 2834466324480 := by
  rw [rectangleCount_three_eq_factorial_mul_sum_permanent,
    ← heightThreeReducedCount, heightThreeReducedCount_eight]
  norm_num

end Certificates

end LatinRectangles
