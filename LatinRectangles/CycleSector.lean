import LatinRectangles.PartitionWeight
import LatinRectangles.CycleSeries
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The zero-excess alternating-cycle sector

This file isolates the exact finite combinatorics of the zero-incidence-excess
sector and connects its factorial normalization with the trace/log-determinant
series.
-/

open scoped BigOperators

namespace LatinRectangles

/-- A surviving connected pair is an alternating cycle precisely when every
incidence vertex has labelled degree two.  This definition deliberately uses
the labelled multigraph degrees, so it includes the two-vertex doubled edge. -/
def IsAlternatingCyclePair {r : ℕ} (ρ σ : LabelPartition r) : Prop :=
  PartitionPairConnected ρ σ ∧
    (∀ B : ↥ρ.parts, B.1.card = 2) ∧
    ∀ B : ↥σ.parts, B.1.card = 2

noncomputable instance {r : ℕ} (ρ σ : LabelPartition r) :
    Decidable (IsAlternatingCyclePair ρ σ) := Classical.propDecidable _

abbrev RawAlternatingCyclePair (ell : ℕ) :=
  {p : LabelPartition (2 * ell) × LabelPartition (2 * ell) //
    IsAlternatingCyclePair p.1 p.2}

/-- Zero excess in the connected no-singleton sector is exactly the
alternating-cycle sector. -/
theorem isAlternatingCyclePair_of_incidenceExcess_eq_zero {r : ℕ}
    (ρ σ : LabelPartition r) (hconn : PartitionPairConnected ρ σ)
    (hρ : NoSingletonBlocks ρ) (hσ : NoSingletonBlocks σ)
    (hg : incidenceExcess ρ σ = 0) :
    IsAlternatingCyclePair ρ σ := by
  exact ⟨hconn, all_blocks_card_two_of_incidenceExcess_eq_zero ρ σ hρ hσ hg⟩

theorem noSingletonBlocks_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ) :
    NoSingletonBlocks ρ ∧ NoSingletonBlocks σ := by
  constructor
  · intro B
    rw [h.2.1 B]
  · intro B
    rw [h.2.2 B]

/-- Conversely, an alternating cycle has zero incidence excess. -/
theorem incidenceExcess_eq_zero_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ) :
    incidenceExcess ρ σ = 0 := by
  obtain ⟨hρ, hσ⟩ := noSingletonBlocks_of_isAlternatingCyclePair h
  have hρsum : (∑ B : ↥ρ.parts, B.1.card) = r := by
    calc
      (∑ B : ↥ρ.parts, B.1.card) =
          ∑ B ∈ ρ.parts, B.card :=
        Finset.sum_coe_sort ρ.parts (fun B ↦ B.card)
      _ = r := by simpa using ρ.sum_card_parts
  have hσsum : (∑ B : ↥σ.parts, B.1.card) = r := by
    calc
      (∑ B : ↥σ.parts, B.1.card) =
          ∑ B ∈ σ.parts, B.card :=
        Finset.sum_coe_sort σ.parts (fun B ↦ B.card)
      _ = r := by simpa using σ.sum_card_parts
  have hρcard : 2 * Fintype.card ↥ρ.parts = r := by
    calc
      2 * Fintype.card ↥ρ.parts = ∑ B : ↥ρ.parts, 2 := by
        simp [mul_comm]
      _ = ∑ B : ↥ρ.parts, B.1.card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (h.2.1 B).symm
      _ = r := hρsum
  have hσcard : 2 * Fintype.card ↥σ.parts = r := by
    calc
      2 * Fintype.card ↥σ.parts = ∑ B : ↥σ.parts, 2 := by
        simp [mul_comm]
      _ = ∑ B : ↥σ.parts, B.1.card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (h.2.2 B).symm
      _ = r := hσsum
  rw [incidenceExcess]
  omega

theorem isAlternatingCyclePair_iff {r : ℕ}
    (ρ σ : LabelPartition r) (hconn : PartitionPairConnected ρ σ)
    (hρ : NoSingletonBlocks ρ) (hσ : NoSingletonBlocks σ) :
    IsAlternatingCyclePair ρ σ ↔ incidenceExcess ρ σ = 0 := by
  constructor
  · exact incidenceExcess_eq_zero_of_isAlternatingCyclePair
  · exact isAlternatingCyclePair_of_incidenceExcess_eq_zero ρ σ hconn hρ hσ

/-- The length on either side of an alternating bipartite cycle. -/
theorem exists_half_labels_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ) :
    ∃ ell : ℕ, r = 2 * ell ∧
      Fintype.card ↥ρ.parts = ell ∧ Fintype.card ↥σ.parts = ell := by
  obtain ⟨hρ, hσ⟩ := noSingletonBlocks_of_isAlternatingCyclePair h
  exact exists_half_card_parts_of_incidenceExcess_eq_zero ρ σ hρ hσ
    (incidenceExcess_eq_zero_of_isAlternatingCyclePair h)

/-- A canonical encoding of a labelled alternating cycle is a cyclic
successor permutation on all `2*ell` edge labels.  Starting at label zero,
successive edges alternate between a row-pair and a column-pair. -/
abbrev LabelledAlternatingCycle (ell : ℕ) :=
  {p : Equiv.Perm (Fin (2 * ell)) // p.cycleType = {2 * ell}}

/-- Exact labelled alternating-cycle count. -/
theorem card_labelledAlternatingCycle (ell : ℕ) (hell : 0 < ell) :
    Fintype.card (LabelledAlternatingCycle ell) = (2 * ell - 1).factorial := by
  classical
  rw [Fintype.card_subtype]
  simpa using Equiv.Perm.card_of_cycleType_singleton
    (α := Fin (2 * ell)) (n := 2 * ell) (by omega) (by simp)

/-- The cycle count in the paper's quotient form `(2ell)!/(2ell)`. -/
theorem card_labelledAlternatingCycle_eq_factorial_div (ell : ℕ)
    (hell : 0 < ell) :
    Fintype.card (LabelledAlternatingCycle ell) =
      (2 * ell).factorial / (2 * ell) := by
  rw [card_labelledAlternatingCycle ell hell]
  have hne : 2 * ell ≠ 0 := by omega
  rw [← Nat.mul_factorial_pred hne]
  simp [hne]

/-- Every pair partition has the expected exact Möbius sign. -/
theorem partitionMobius_eq_neg_one_pow_of_all_blocks_two {r : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2) :
    partitionMobius P = (-1 : ℤ) ^ Fintype.card ↥P.parts := by
  rw [partitionMobius]
  simp_rw [hP]
  simp

/-- The two Möbius weights of an alternating cycle multiply to one. -/
theorem partitionMobius_mul_eq_one_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ) :
    partitionMobius ρ * partitionMobius σ = 1 := by
  rw [partitionMobius_eq_neg_one_pow_of_all_blocks_two ρ h.2.1,
    partitionMobius_eq_neg_one_pow_of_all_blocks_two σ h.2.2]
  obtain ⟨ell, _hr, hρcard, hσcard⟩ :=
    exists_half_labels_of_isAlternatingCyclePair h
  rw [hρcard, hσcard, ← pow_add]
  simp

/-! ## The partner involution of a pair partition -/

noncomputable def pairPartner {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) (l : Fin r) : Fin r := by
  have hl : l ∈ (partitionBlock P l).1 := partitionBlock_mem P l
  have hc : ((partitionBlock P l).1.erase l).card = 1 := by
    rw [Finset.card_erase_of_mem hl, hP]
  exact Classical.choose (Finset.card_eq_one.mp hc)

theorem erase_partitionBlock_eq_singleton_pairPartner {r : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    (l : Fin r) :
    (partitionBlock P l).1.erase l = {pairPartner P hP l} := by
  have hl : l ∈ (partitionBlock P l).1 := partitionBlock_mem P l
  have hc : ((partitionBlock P l).1.erase l).card = 1 := by
    rw [Finset.card_erase_of_mem hl, hP]
  exact Classical.choose_spec (Finset.card_eq_one.mp hc)

theorem pairPartner_ne {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) (l : Fin r) :
    pairPartner P hP l ≠ l := by
  have hm : pairPartner P hP l ∈ (partitionBlock P l).1.erase l := by
    rw [erase_partitionBlock_eq_singleton_pairPartner P hP l]
    simp
  exact (Finset.mem_erase.mp hm).1

theorem pairPartner_mem_partitionBlock {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) (l : Fin r) :
    pairPartner P hP l ∈ (partitionBlock P l).1 := by
  have hm : pairPartner P hP l ∈ (partitionBlock P l).1.erase l := by
    rw [erase_partitionBlock_eq_singleton_pairPartner P hP l]
    simp
  exact (Finset.mem_erase.mp hm).2

theorem partitionBlock_pairPartner {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) (l : Fin r) :
    partitionBlock P (pairPartner P hP l) = partitionBlock P l := by
  exact partitionBlock_eq_of_mem P _ _ (pairPartner_mem_partitionBlock P hP l)

theorem pairPartner_involutive {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) :
    Function.Involutive (pairPartner P hP) := by
  intro l
  have hblock := partitionBlock_pairPartner P hP l
  have hlmem : l ∈
      (partitionBlock P (pairPartner P hP l)).1.erase (pairPartner P hP l) := by
    rw [hblock]
    exact Finset.mem_erase.mpr ⟨(pairPartner_ne P hP l).symm,
      partitionBlock_mem P l⟩
  rw [erase_partitionBlock_eq_singleton_pairPartner P hP
    (pairPartner P hP l)] at hlmem
  exact (Finset.mem_singleton.mp hlmem).symm

noncomputable def pairPartnerPerm {r : ℕ} (P : LabelPartition r)
    (hP : ∀ B : ↥P.parts, B.1.card = 2) : Equiv.Perm (Fin r) where
  toFun := pairPartner P hP
  invFun := pairPartner P hP
  left_inv := pairPartner_involutive P hP
  right_inv := pairPartner_involutive P hP

/-! ## Relabelling invariance of contractions -/

/-- A simultaneous equivalence of the label set and the two block sets does
not change a partition contraction.  This is the precise relabelling lemma
used to identify every alternating-cycle contraction with the canonical one. -/
theorem partitionContraction_eq_of_incidenceEquiv {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (ρ σ ρ' σ' : LabelPartition r)
    (eρ : ↥ρ.parts ≃ ↥ρ'.parts) (eσ : ↥σ.parts ≃ ↥σ'.parts)
    (eL : Fin r ≃ Fin r)
    (hρ : ∀ l : Fin r, eρ (partitionBlock ρ l) =
      partitionBlock ρ' (eL l))
    (hσ : ∀ l : Fin r, eσ (partitionBlock σ l) =
      partitionBlock σ' (eL l)) :
    partitionContraction E ρ σ = partitionContraction E ρ' σ' := by
  classical
  rw [partitionContraction, partitionContraction]
  apply Fintype.sum_equiv
    (eρ.arrowCongr (Equiv.refl (Fin n)))
  intro α
  apply Fintype.sum_equiv
    (eσ.arrowCongr (Equiv.refl (Fin n)))
  intro β
  apply Fintype.prod_equiv eL
  intro l
  simp only [Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply]
  rw [← hρ l, ← hσ l]
  simp

/-! ## Kernel presentations of pair partitions -/

/-- The partition of a finite label set into the fibres of a code map. -/
noncomputable def kernelLabelPartition {r k : ℕ} (f : Fin r → Fin k) :
    LabelPartition r := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

theorem mem_kernelLabelPartition_part_iff {r k : ℕ}
    (f : Fin r → Fin k) (x y : Fin r) :
    y ∈ (kernelLabelPartition f).part x ↔ f x = f y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

noncomputable def kernelBlockRepresentative {r k : ℕ}
    (f : Fin r → Fin k) (B : ↥(kernelLabelPartition f).parts) : Fin r :=
  Classical.choose ((kernelLabelPartition f).nonempty_of_mem_parts B.2)

theorem kernelBlockRepresentative_mem {r k : ℕ}
    (f : Fin r → Fin k) (B : ↥(kernelLabelPartition f).parts) :
    kernelBlockRepresentative f B ∈ B.1 :=
  Classical.choose_spec ((kernelLabelPartition f).nonempty_of_mem_parts B.2)

/-- If the code is onto, its fibre partition's block type is canonically
equivalent to the code type. -/
noncomputable def kernelPartsEquiv {r k : ℕ} (f : Fin r → Fin k)
    (hf : Function.Surjective f) :
    ↥(kernelLabelPartition f).parts ≃ Fin k where
  toFun B := f (kernelBlockRepresentative f B)
  invFun q := partitionBlock (kernelLabelPartition f) (Classical.choose (hf q))
  left_inv B := by
    apply Subtype.ext
    apply (kernelLabelPartition f).part_eq_of_mem B.2
    have hrep : kernelBlockRepresentative f B ∈ B.1 :=
      kernelBlockRepresentative_mem f B
    have hcode : f (kernelBlockRepresentative f B) =
        f (Classical.choose (hf (f (kernelBlockRepresentative f B)))) := by
      exact (Classical.choose_spec (hf _)).symm
    rw [← (kernelLabelPartition f).part_eq_of_mem B.2 hrep]
    exact (mem_kernelLabelPartition_part_iff f _ _).2 hcode
  right_inv q := by
    have hchoice : f (Classical.choose (hf q)) = q :=
      Classical.choose_spec (hf q)
    let B := partitionBlock (kernelLabelPartition f) (Classical.choose (hf q))
    have hrep : kernelBlockRepresentative f B ∈ B.1 :=
      kernelBlockRepresentative_mem f B
    have hmem : kernelBlockRepresentative f B ∈
        (kernelLabelPartition f).part (Classical.choose (hf q)) := by
      simpa only [B, partitionBlock] using hrep
    have hcode := (mem_kernelLabelPartition_part_iff f _ _).1 hmem
    exact hcode.symm.trans hchoice

@[simp] theorem kernelPartsEquiv_partitionBlock {r k : ℕ}
    (f : Fin r → Fin k) (hf : Function.Surjective f) (l : Fin r) :
    kernelPartsEquiv f hf (partitionBlock (kernelLabelPartition f) l) = f l := by
  change f (kernelBlockRepresentative f
    (partitionBlock (kernelLabelPartition f) l)) = f l
  exact ((mem_kernelLabelPartition_part_iff f l _).1
    (kernelBlockRepresentative_mem f _)).symm

/-- Positions around a `2*ell`-cycle, split into a side index and a bit. -/
def cycleSlotEquiv (ell : ℕ) : Fin ell × Fin 2 ≃ Fin (2 * ell) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm ell 2))

def canonicalCycleRowCode (ell : ℕ) : Fin (2 * ell) → Fin ell :=
  fun l ↦ (cycleSlotEquiv ell).symm l |>.1

def canonicalCycleColumnCode (ell : ℕ) : Fin (2 * ell) → Fin ell :=
  fun l ↦
    let qb := (cycleSlotEquiv ell).symm l
    if qb.2 = 0 then qb.1 else finRotate ell qb.1

theorem canonicalCycleRowCode_surjective (ell : ℕ) :
    Function.Surjective (canonicalCycleRowCode ell) := by
  intro q
  refine ⟨cycleSlotEquiv ell (q, 0), ?_⟩
  simp [canonicalCycleRowCode]

theorem canonicalCycleColumnCode_surjective (ell : ℕ) :
    Function.Surjective (canonicalCycleColumnCode ell) := by
  intro q
  refine ⟨cycleSlotEquiv ell (q, 0), ?_⟩
  simp [canonicalCycleColumnCode]

noncomputable def canonicalCycleRowPartition (ell : ℕ) :
    LabelPartition (2 * ell) :=
  kernelLabelPartition (canonicalCycleRowCode ell)

noncomputable def canonicalCycleColumnPartition (ell : ℕ) :
    LabelPartition (2 * ell) :=
  kernelLabelPartition (canonicalCycleColumnCode ell)

noncomputable def canonicalCycleRowFiberEquiv (ell : ℕ) (l : Fin (2 * ell)) :
    {x : Fin (2 * ell) //
      x ∈ (canonicalCycleRowPartition ell).part l} ≃ Fin 2 := by
  classical
  apply Equiv.ofBijective
    (fun x ↦ ((cycleSlotEquiv ell).symm x.1).2)
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (cycleSlotEquiv ell).symm.injective
    apply Prod.ext
    · have hx := (mem_kernelLabelPartition_part_iff
          (canonicalCycleRowCode ell) l x.1).1 (by
            simpa only [canonicalCycleRowPartition] using x.2)
      have hy := (mem_kernelLabelPartition_part_iff
          (canonicalCycleRowCode ell) l y.1).1 (by
            simpa only [canonicalCycleRowPartition] using y.2)
      simpa only [canonicalCycleRowCode] using hx.symm.trans hy
    · exact hxy
  · intro c
    refine ⟨⟨cycleSlotEquiv ell
      ((cycleSlotEquiv ell).symm l |>.1, c), ?_⟩, by simp⟩
    rw [canonicalCycleRowPartition, mem_kernelLabelPartition_part_iff]
    simp [canonicalCycleRowCode]

noncomputable def canonicalCycleColumnFiberEquiv (ell : ℕ) (l : Fin (2 * ell)) :
    {x : Fin (2 * ell) //
      x ∈ (canonicalCycleColumnPartition ell).part l} ≃ Fin 2 := by
  classical
  apply Equiv.ofBijective
    (fun x ↦ ((cycleSlotEquiv ell).symm x.1).2)
  constructor
  · intro x y hxy
    change ((cycleSlotEquiv ell).symm x.1).2 =
      ((cycleSlotEquiv ell).symm y.1).2 at hxy
    apply Subtype.ext
    apply (cycleSlotEquiv ell).symm.injective
    apply Prod.ext
    · have hx := (mem_kernelLabelPartition_part_iff
          (canonicalCycleColumnCode ell) l x.1).1 (by
            simpa only [canonicalCycleColumnPartition] using x.2)
      have hy := (mem_kernelLabelPartition_part_iff
          (canonicalCycleColumnCode ell) l y.1).1 (by
            simpa only [canonicalCycleColumnPartition] using y.2)
      have hcode : canonicalCycleColumnCode ell x.1 =
          canonicalCycleColumnCode ell y.1 := hx.symm.trans hy
      by_cases hc : ((cycleSlotEquiv ell).symm x.1).2 = 0
      · have hcy : ((cycleSlotEquiv ell).symm y.1).2 = 0 := hxy.symm ▸ hc
        simpa [canonicalCycleColumnCode, hc, hcy] using hcode
      · have hcy : ((cycleSlotEquiv ell).symm y.1).2 ≠ 0 := by
          intro hy0
          exact hc (hxy.trans hy0)
        apply (finRotate ell).injective
        simpa [canonicalCycleColumnCode, hc, hcy] using hcode
    · exact hxy
  · intro c
    by_cases hc : c = 0
    · subst c
      refine ⟨⟨cycleSlotEquiv ell
        (canonicalCycleColumnCode ell l, 0), ?_⟩, by simp⟩
      rw [canonicalCycleColumnPartition, mem_kernelLabelPartition_part_iff]
      simp [canonicalCycleColumnCode]
    · have hc1 : c = 1 := Fin.eq_one_of_ne_zero c hc
      refine ⟨⟨cycleSlotEquiv ell
        ((finRotate ell).symm (canonicalCycleColumnCode ell l), c), ?_⟩, by simp⟩
      rw [canonicalCycleColumnPartition, mem_kernelLabelPartition_part_iff]
      simp [canonicalCycleColumnCode, hc1]

theorem canonicalCycleRowPartition_blocks_card_two (ell : ℕ) :
    ∀ B : ↥(canonicalCycleRowPartition ell).parts, B.1.card = 2 := by
  intro B
  obtain ⟨l, hl⟩ :=
    (canonicalCycleRowPartition ell).nonempty_of_mem_parts B.2
  have hpart : (canonicalCycleRowPartition ell).part l = B.1 :=
    (canonicalCycleRowPartition ell).part_eq_of_mem B.2 hl
  rw [← hpart, ← Fintype.card_coe]
  exact Fintype.card_congr (canonicalCycleRowFiberEquiv ell l) |>.trans (by simp)

theorem canonicalCycleColumnPartition_blocks_card_two (ell : ℕ) :
    ∀ B : ↥(canonicalCycleColumnPartition ell).parts, B.1.card = 2 := by
  intro B
  obtain ⟨l, hl⟩ :=
    (canonicalCycleColumnPartition ell).nonempty_of_mem_parts B.2
  have hpart : (canonicalCycleColumnPartition ell).part l = B.1 :=
    (canonicalCycleColumnPartition ell).part_eq_of_mem B.2 hl
  rw [← hpart, ← Fintype.card_coe]
  exact Fintype.card_congr (canonicalCycleColumnFiberEquiv ell l) |>.trans (by simp)

/-- The canonical pair contraction written directly in its alternating
row/column fibre coordinates. -/
theorem canonicalCycleContraction_eq_tensor {n ell : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    partitionContraction E (canonicalCycleRowPartition ell)
        (canonicalCycleColumnPartition ell) =
      ∑ a : Fin ell → Fin n,
        ∑ b : Fin ell → Fin n,
          ∏ l : Fin (2 * ell),
            E (a (canonicalCycleRowCode ell l))
              (b (canonicalCycleColumnCode ell l)) := by
  classical
  rw [partitionContraction]
  apply Fintype.sum_equiv
    ((kernelPartsEquiv (canonicalCycleRowCode ell)
      (canonicalCycleRowCode_surjective ell)).arrowCongr (Equiv.refl (Fin n)))
  intro α
  apply Fintype.sum_equiv
    ((kernelPartsEquiv (canonicalCycleColumnCode ell)
      (canonicalCycleColumnCode_surjective ell)).arrowCongr (Equiv.refl (Fin n)))
  intro β
  apply Finset.prod_congr rfl
  intro l hl
  simp only [canonicalCycleRowPartition, canonicalCycleColumnPartition,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
  have hrow :
      (kernelPartsEquiv (canonicalCycleRowCode ell)
          (canonicalCycleRowCode_surjective ell)).symm
          (canonicalCycleRowCode ell l) =
        partitionBlock (kernelLabelPartition (canonicalCycleRowCode ell)) l := by
    apply (kernelPartsEquiv (canonicalCycleRowCode ell)
      (canonicalCycleRowCode_surjective ell)).injective
    simp
  have hcolumn :
      (kernelPartsEquiv (canonicalCycleColumnCode ell)
          (canonicalCycleColumnCode_surjective ell)).symm
          (canonicalCycleColumnCode ell l) =
        partitionBlock (kernelLabelPartition (canonicalCycleColumnCode ell)) l := by
    apply (kernelPartsEquiv (canonicalCycleColumnCode ell)
      (canonicalCycleColumnCode_surjective ell)).injective
    simp
  rw [hrow, hcolumn]

/-- Summing the row labels of the canonical alternating tensor contracts
each adjacent edge pair into one Gram-matrix entry. -/
theorem canonicalCycleContraction_eq_gramCycleTensor {n ell : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    partitionContraction E (canonicalCycleRowPartition ell)
        (canonicalCycleColumnPartition ell) =
      ∑ b : Fin ell → Fin n,
        ∏ q : Fin ell,
          permanentGram E (b q) (b (finRotate ell q)) := by
  classical
  rw [canonicalCycleContraction_eq_tensor]
  have hprod : ∀ (a b : Fin ell → Fin n),
      (∏ l : Fin (2 * ell),
          E (a (canonicalCycleRowCode ell l))
            (b (canonicalCycleColumnCode ell l))) =
        ∏ q : Fin ell,
          E (a q) (b q) * E (a q) (b (finRotate ell q)) := by
    intro a b
    calc
      (∏ l : Fin (2 * ell),
          E (a (canonicalCycleRowCode ell l))
            (b (canonicalCycleColumnCode ell l))) =
          ∏ qb : Fin ell × Fin 2,
            E (a (canonicalCycleRowCode ell (cycleSlotEquiv ell qb)))
              (b (canonicalCycleColumnCode ell (cycleSlotEquiv ell qb))) := by
        symm
        apply Fintype.prod_equiv (cycleSlotEquiv ell)
        intro qb
        rfl
      _ = ∏ q : Fin ell,
          E (a q) (b q) * E (a q) (b (finRotate ell q)) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro q hq
        rw [Fin.prod_univ_two]
        simp [canonicalCycleRowCode, canonicalCycleColumnCode]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp_rw [hprod]
  calc
    (∑ a : Fin ell → Fin n,
        ∏ q : Fin ell,
          E (a q) (b q) * E (a q) (b (finRotate ell q))) =
        ∏ q : Fin ell,
          ∑ i : Fin n, E i (b q) * E i (b (finRotate ell q)) := by
      symm
      exact Fintype.prod_sum
        (fun q i ↦ E i (b q) * E i (b (finRotate ell q)))
    _ = ∏ q : Fin ell,
        permanentGram E (b q) (b (finRotate ell q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      simp [permanentGram, Matrix.mul_apply]

/-- Concrete relabelling data identifying a raw partition pair with the
canonical alternating cycle. -/
structure CycleIncidencePresentation {ell : ℕ}
    (ρ σ : LabelPartition (2 * ell)) where
  rowEquiv : ↥ρ.parts ≃ ↥(canonicalCycleRowPartition ell).parts
  columnEquiv : ↥σ.parts ≃ ↥(canonicalCycleColumnPartition ell).parts
  labelEquiv : Fin (2 * ell) ≃ Fin (2 * ell)
  row_block : ∀ l,
    rowEquiv (partitionBlock ρ l) =
      partitionBlock (canonicalCycleRowPartition ell) (labelEquiv l)
  column_block : ∀ l,
    columnEquiv (partitionBlock σ l) =
      partitionBlock (canonicalCycleColumnPartition ell) (labelEquiv l)

/-- Every presented raw alternating cycle has the canonical Gram-cycle
tensor as its contraction, with no appeal to an isomorphism heuristic. -/
theorem partitionContraction_eq_gramCycleTensor_of_presentation
    {n ell : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    {ρ σ : LabelPartition (2 * ell)}
    (P : CycleIncidencePresentation ρ σ) :
    partitionContraction E ρ σ =
      ∑ b : Fin ell → Fin n,
        ∏ q : Fin ell,
          permanentGram E (b q) (b (finRotate ell q)) := by
  rw [partitionContraction_eq_of_incidenceEquiv E ρ σ
    (canonicalCycleRowPartition ell) (canonicalCycleColumnPartition ell)
    P.rowEquiv P.columnEquiv P.labelEquiv P.row_block P.column_block]
  exact canonicalCycleContraction_eq_gramCycleTensor E

/-- The normalized contribution of all labelled cycles of length `2*ell`,
once relabelling invariance identifies their common contraction. -/
noncomputable def normalizedCycleCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ell : ℕ) : ℝ :=
  Matrix.trace ((permanentGram E) ^ ell) / (2 * ell : ℝ)

/-- The doubled-edge contraction is the first Gram trace. -/
theorem partitionContraction_doubledEdge_eq_trace {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    partitionContraction E (indiscreteLabelPartition 2 (by omega))
        (indiscreteLabelPartition 2 (by omega)) =
      Matrix.trace (permanentGram E) := by
  rw [partitionContraction_indiscrete]
  simp only [permanentGram, Matrix.trace]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change E j i ^ 2 = E j i * E j i
  ring

theorem normalizedCycleCoefficient_one {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    normalizedCycleCoefficient E 1 =
      (1 / 2 : ℝ) *
        partitionContraction E (indiscreteLabelPartition 2 (by omega))
          (indiscreteLabelPartition 2 (by omega)) := by
  rw [normalizedCycleCoefficient, pow_one,
    partitionContraction_doubledEdge_eq_trace]
  ring

/-- The exact factorial cancellation behind the coefficient `1/(2ell)`. -/
theorem factorial_normalized_cycle_count (ell : ℕ) (hell : 0 < ell) :
    ((Fintype.card (LabelledAlternatingCycle ell) : ℝ) /
        ((2 * ell).factorial : ℝ)) = 1 / (2 * ell : ℝ) := by
  rw [card_labelledAlternatingCycle ell hell]
  have hne : (2 * ell : ℝ) ≠ 0 := by positivity
  have hfact : ((2 * ell).factorial : ℝ) =
      (2 * ell : ℝ) * ((2 * ell - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * ell ≠ 0)).symm
  rw [hfact]
  have hpred : (((2 * ell - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne, hpred]

theorem normalizedCycleCoefficient_eq_count_mul_trace {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ell : ℕ) (hell : 0 < ell) :
    normalizedCycleCoefficient E ell =
      ((Fintype.card (LabelledAlternatingCycle ell) : ℝ) /
        ((2 * ell).factorial : ℝ)) *
          Matrix.trace ((permanentGram E) ^ ell) := by
  rw [normalizedCycleCoefficient, factorial_normalized_cycle_count ell hell]
  ring

/-- Degree `2(m+1)` of the normalized cycle sector is exactly the trace
term used by the determinant series. -/
theorem normalizedCycleCoefficient_succ_eq_seriesTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (m : ℕ) :
    normalizedCycleCoefficient ((1 / t) • E) (m + 1) =
      permanentCycleSeriesTerm E t m := by
  rw [normalizedCycleCoefficient, permanentCycleSeriesTerm_eq_trace,
    permanentGram, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, scaledPermanentGram]
  rw [permanentGram]
  have hscalar : 1 / t * (1 / t) = 1 / t ^ 2 := by ring
  rw [hscalar]
  norm_num [Nat.cast_add]

/-- Complete resummation of the finite-combinatorial cycle coefficients to
the determinant potential. -/
theorem hasSum_normalizedCycleCoefficient {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    HasSum (fun m : ℕ ↦ normalizedCycleCoefficient ((1 / t) • E) (m + 1))
      (permanentDeterminantPotential E t) := by
  simpa only [normalizedCycleCoefficient_succ_eq_seriesTerm] using
    hasSum_permanentCycleSeriesTerm_determinant h hs ht hsmall

end LatinRectangles
