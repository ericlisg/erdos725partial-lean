import LatinRectangles.Permanent
import Mathlib.Data.Setoid.Partition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected partition contractions

Finite definitions for the pair-of-partitions form of the matching cluster
expansion.  A partition is represented by a `Finpartition` of the full label
set.  Its parts themselves form a finite type, which is exactly the vertex
type needed for the bipartite incidence multigraph.
-/

open scoped BigOperators

namespace LatinRectangles

abbrev LabelPartition (r : ℕ) :=
  Finpartition (Finset.univ : Finset (Fin r))

def indiscreteLabelPartition (r : ℕ) (hr : 0 < r) : LabelPartition r :=
  Finpartition.indiscrete (by
    intro h
    have hmem : (⟨0, hr⟩ : Fin r) ∈
        (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
    rw [h] at hmem
    simp at hmem)

/-- The part of `P` containing a label, bundled as a vertex of the incidence
graph. -/
def partitionBlock {r : ℕ} (P : LabelPartition r) (l : Fin r) :
    ↥P.parts :=
  ⟨P.part l, P.part_mem.mpr (Finset.mem_univ l)⟩

/-- The partition-lattice Möbius weight
`∏_B (-1)^(|B|-1) (|B|-1)!`. -/
noncomputable def partitionMobius {r : ℕ} (P : LabelPartition r) : ℤ :=
  ∏ B : ↥P.parts,
    (-1 : ℤ) ^ (B.1.card - 1) * (B.1.card - 1).factorial

/-- The contraction `E^ρ_σ` from the paper. -/
noncomputable def partitionContraction {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (ρ σ : LabelPartition r) : ℝ :=
  ∑ α : ↥ρ.parts → Fin n,
    ∑ β : ↥σ.parts → Fin n,
      ∏ l : Fin r,
        E (α (partitionBlock ρ l)) (β (partitionBlock σ l))

/-- Bipartite incidence multigraph, with parallel labelled edges forgotten.
Connectivity is unaffected by forgetting their multiplicities. -/
def partitionIncidenceGraph {r : ℕ} (ρ σ : LabelPartition r) :
    SimpleGraph (↥ρ.parts ⊕ ↥σ.parts) where
  Adj u v :=
    match u, v with
    | Sum.inl A, Sum.inr B =>
        ∃ l : Fin r, l ∈ A.1 ∧ l ∈ B.1
    | Sum.inr B, Sum.inl A =>
        ∃ l : Fin r, l ∈ A.1 ∧ l ∈ B.1
    | _, _ => False
  symm := by
    intro u v
    cases u <;> cases v <;> simp_all
  loopless := by
    intro u
    cases u <;> simp

def PartitionPairConnected {r : ℕ} (ρ σ : LabelPartition r) : Prop :=
  (partitionIncidenceGraph ρ σ).Connected

noncomputable instance {r : ℕ} (ρ σ : LabelPartition r) :
    Decidable (PartitionPairConnected ρ σ) := Classical.propDecidable _

/-- A partition has no singleton blocks. -/
def NoSingletonBlocks {r : ℕ} (P : LabelPartition r) : Prop :=
  ∀ B : ↥P.parts, 2 ≤ B.1.card

noncomputable instance {r : ℕ} (P : LabelPartition r) :
    Decidable (NoSingletonBlocks P) := Classical.propDecidable _

/-- Incidence excess `g=r-|ρ|-|σ|`, truncated subtraction being harmless on
the surviving connected minimum-degree-two sector. -/
def incidenceExcess {r : ℕ} (ρ σ : LabelPartition r) : ℕ :=
  r - Fintype.card ↥ρ.parts - Fintype.card ↥σ.parts

theorem card_parts_eq_fintype_card {r : ℕ} (P : LabelPartition r) :
    P.parts.card = Fintype.card ↥P.parts := by
  simp

/-- A partition without singleton blocks uses at most half as many blocks
as labels. -/
theorem two_mul_card_parts_le_of_noSingleton {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P) :
    2 * Fintype.card ↥P.parts ≤ r := by
  have hsum : ∑ B : ↥P.parts, 2 ≤ ∑ B : ↥P.parts, B.1.card := by
    apply Finset.sum_le_sum
    intro B hB
    exact hP B
  have hparts := P.sum_card_parts
  have hsumcard : (∑ B : ↥P.parts, B.1.card) = r := by
    calc
      (∑ B : ↥P.parts, B.1.card) =
          ∑ B ∈ P.parts, B.card :=
        Finset.sum_coe_sort P.parts (fun B ↦ B.card)
      _ = r := by simpa using hparts
  rw [hsumcard] at hsum
  simpa [mul_comm] using hsum

/-- On the surviving no-singleton sector, the incidence excess is genuine
subtraction: the number of incidence vertices is at most the number of
labelled edges. -/
theorem card_parts_add_card_parts_le {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : NoSingletonBlocks ρ) (hσ : NoSingletonBlocks σ) :
    Fintype.card ↥ρ.parts + Fintype.card ↥σ.parts ≤ r := by
  have hρ' := two_mul_card_parts_le_of_noSingleton ρ hρ
  have hσ' := two_mul_card_parts_le_of_noSingleton σ hσ
  omega

theorem incidenceExcess_add_card_parts {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : NoSingletonBlocks ρ) (hσ : NoSingletonBlocks σ) :
    incidenceExcess ρ σ +
        Fintype.card ↥ρ.parts + Fintype.card ↥σ.parts = r := by
  rw [incidenceExcess]
  have hle := card_parts_add_card_parts_le ρ σ hρ hσ
  omega

/-- If a no-singleton partition attains the extremal block count, every
block is a pair. -/
theorem all_blocks_card_two_of_two_mul_card_parts_eq {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P)
    (hcard : 2 * Fintype.card ↥P.parts = r) :
    ∀ B : ↥P.parts, B.1.card = 2 := by
  have hsumcard : (∑ B : ↥P.parts, B.1.card) = r := by
    calc
      (∑ B : ↥P.parts, B.1.card) =
          ∑ B ∈ P.parts, B.card :=
        Finset.sum_coe_sort P.parts (fun B ↦ B.card)
      _ = r := by simpa using P.sum_card_parts
  have hdefect : (∑ B : ↥P.parts, (B.1.card - 2)) = 0 := by
    rw [Finset.sum_tsub_distrib]
    · rw [hsumcard]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply Nat.sub_eq_zero_of_le
      show r ≤ Fintype.card ↥P.parts * 2
      omega
    · intro B hB
      exact hP B
  intro B
  have hz : B.1.card - 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdefect B
      (Finset.mem_univ B)
  have hBle := hP B
  omega

/-- Excess zero forces both sides of the incidence multigraph to consist
entirely of degree-two vertices.  This is the numerical core of the cycle
classification, including the doubled-edge cycle at degree two. -/
theorem all_blocks_card_two_of_incidenceExcess_eq_zero {r : ℕ}
    (ρ σ : LabelPartition r) (hρ : NoSingletonBlocks ρ)
    (hσ : NoSingletonBlocks σ) (hg : incidenceExcess ρ σ = 0) :
    (∀ B : ↥ρ.parts, B.1.card = 2) ∧
      ∀ B : ↥σ.parts, B.1.card = 2 := by
  have hadd := incidenceExcess_add_card_parts ρ σ hρ hσ
  rw [hg, zero_add] at hadd
  have hρle := two_mul_card_parts_le_of_noSingleton ρ hρ
  have hσle := two_mul_card_parts_le_of_noSingleton σ hσ
  have hρeq : 2 * Fintype.card ↥ρ.parts = r := by omega
  have hσeq : 2 * Fintype.card ↥σ.parts = r := by omega
  exact ⟨all_blocks_card_two_of_two_mul_card_parts_eq ρ hρ hρeq,
    all_blocks_card_two_of_two_mul_card_parts_eq σ hσ hσeq⟩

/-- The finite connected-partition coefficient before multiplication by
`z^r`. -/
noncomputable def connectedPartitionCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  (1 / (r.factorial : ℝ)) *
    ∑ ρ : LabelPartition r,
      ∑ σ : LabelPartition r,
        if PartitionPairConnected ρ σ then
          (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
            partitionContraction E ρ σ
        else 0

theorem partitionBlock_mem {r : ℕ} (P : LabelPartition r) (l : Fin r) :
    l ∈ (partitionBlock P l).1 := by
  exact P.mem_part (Finset.mem_univ l)

theorem partitionBlock_eq_of_mem {r : ℕ} (P : LabelPartition r)
    (l : Fin r) (B : ↥P.parts) (hl : l ∈ B.1) :
    partitionBlock P l = B := by
  apply Subtype.ext
  exact P.part_eq_of_mem B.2 hl

/-- Each label supplies an incidence edge between its two blocks. -/
theorem partition_blocks_adj {r : ℕ} (ρ σ : LabelPartition r)
    (l : Fin r) :
    (partitionIncidenceGraph ρ σ).Adj
      (Sum.inl (partitionBlock ρ l))
      (Sum.inr (partitionBlock σ l)) := by
  exact ⟨l, partitionBlock_mem ρ l, partitionBlock_mem σ l⟩

/-- A singleton row-part makes the contraction vanish when the columns of
`E` sum to zero. -/
theorem partitionContraction_eq_zero_of_left_singleton {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hcol : ∀ j, ∑ i, E i j = 0)
    (ρ σ : LabelPartition r) (B : ↥ρ.parts) (hBcard : B.1.card = 1) :
    partitionContraction E ρ σ = 0 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    rw [partitionContraction]
    apply Finset.sum_eq_zero
    intro α _
    exact Fin.elim0 (α B)
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  let x₀ : Fin n := ⟨0, hn⟩
  obtain ⟨l, hB⟩ := Finset.card_eq_one.mp hBcard
  have hlB : l ∈ B.1 := by simp [hB]
  have hblock : partitionBlock ρ l = B :=
    partitionBlock_eq_of_mem ρ l B hlB
  let split := Equiv.funSplitAt B (Fin n)
  rw [partitionContraction]
  calc
    (∑ α : ↥ρ.parts → Fin n,
        ∑ β : ↥σ.parts → Fin n,
          ∏ q : Fin r,
            E (α (partitionBlock ρ q)) (β (partitionBlock σ q))) =
      ∑ z : Fin n × ({B' : ↥ρ.parts // B' ≠ B} → Fin n),
        ∑ β : ↥σ.parts → Fin n,
          ∏ q : Fin r,
            E ((split.symm z) (partitionBlock ρ q))
              (β (partitionBlock σ q)) := by
      apply Fintype.sum_equiv split
      intro α
      simp
    _ = ∑ x : Fin n,
        ∑ rest : ({B' : ↥ρ.parts // B' ≠ B} → Fin n),
          ∑ β : ↥σ.parts → Fin n,
            ∏ q : Fin r,
              E ((split.symm (x, rest)) (partitionBlock ρ q))
                (β (partitionBlock σ q)) := by
      exact Fintype.sum_prod_type _
    _ = ∑ rest : ({B' : ↥ρ.parts // B' ≠ B} → Fin n),
        ∑ β : ↥σ.parts → Fin n,
          ∑ x : Fin n,
            ∏ q : Fin r,
              E ((split.symm (x, rest)) (partitionBlock ρ q))
                (β (partitionBlock σ q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro rest _
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro rest _
      apply Finset.sum_eq_zero
      intro β _
      let tail : ℝ :=
        ∏ q ∈ (Finset.univ : Finset (Fin r)).erase l,
          E ((split.symm (x₀, rest)) (partitionBlock ρ q))
            (β (partitionBlock σ q))
      have hprod : ∀ x : Fin n,
          (∏ q : Fin r,
              E ((split.symm (x, rest)) (partitionBlock ρ q))
                (β (partitionBlock σ q))) =
            E x (β (partitionBlock σ l)) * tail := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ
          (fun q : Fin r ↦
            E ((split.symm (x, rest)) (partitionBlock ρ q))
              (β (partitionBlock σ q))) (Finset.mem_univ l)]
        congr 1
        · simp [split, hblock, Equiv.funSplitAt_symm_apply]
        · apply Finset.prod_congr rfl
          intro q hq
          have hql : q ≠ l := Finset.ne_of_mem_erase hq
          have hqB : partitionBlock ρ q ≠ B := by
            intro heq
            have hmem : q ∈ B.1 := by
              rw [← heq]
              exact partitionBlock_mem ρ q
            rw [hB] at hmem
            exact hql (by simpa using hmem)
          simp [split, Equiv.funSplitAt_symm_apply, hqB]
      simp_rw [hprod]
      rw [← Finset.sum_mul, hcol, zero_mul]

theorem partitionContraction_transpose {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (ρ σ : LabelPartition r) :
    partitionContraction (Matrix.transpose E) σ ρ =
      partitionContraction E ρ σ := by
  classical
  rw [partitionContraction, partitionContraction, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rfl

/-- The symmetric singleton-column cancellation. -/
theorem partitionContraction_eq_zero_of_right_singleton {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (ρ σ : LabelPartition r) (B : ↥σ.parts) (hBcard : B.1.card = 1) :
    partitionContraction E ρ σ = 0 := by
  have hcolT : ∀ j, ∑ i, Matrix.transpose E i j = 0 := by
    intro j
    simpa using hrow j
  rw [← partitionContraction_transpose E ρ σ]
  exact partitionContraction_eq_zero_of_left_singleton
    (Matrix.transpose E) hcolT σ ρ B hBcard

theorem exists_singleton_of_not_noSingleton {r : ℕ}
    (P : LabelPartition r) (hP : ¬NoSingletonBlocks P) :
    ∃ B : ↥P.parts, B.1.card = 1 := by
  rw [NoSingletonBlocks] at hP
  push_neg at hP
  obtain ⟨B, hB⟩ := hP
  have hpos : 0 < B.1.card := (P.nonempty_of_mem_parts B.2).card_pos
  exact ⟨B, by omega⟩

/-- Every contraction outside the no-singleton sector vanishes under the
two centering identities. -/
theorem partitionContraction_eq_zero_of_not_noSingleton {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0)
    (ρ σ : LabelPartition r)
    (hbad : ¬(NoSingletonBlocks ρ ∧ NoSingletonBlocks σ)) :
    partitionContraction E ρ σ = 0 := by
  rcases not_and_or.mp hbad with hρ | hσ
  · obtain ⟨B, hB⟩ := exists_singleton_of_not_noSingleton ρ hρ
    exact partitionContraction_eq_zero_of_left_singleton E hcol ρ σ B hB
  · obtain ⟨B, hB⟩ := exists_singleton_of_not_noSingleton σ hσ
    exact partitionContraction_eq_zero_of_right_singleton E hrow ρ σ B hB

/-- The connected coefficient may be restricted exactly to the
minimum-degree-two incidence sector. -/
theorem connectedPartitionCoefficient_eq_noSingleton_sum {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    connectedPartitionCoefficient E r =
      (1 / (r.factorial : ℝ)) *
        ∑ ρ : LabelPartition r,
          ∑ σ : LabelPartition r,
            if PartitionPairConnected ρ σ ∧
                NoSingletonBlocks ρ ∧ NoSingletonBlocks σ then
              (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
                partitionContraction E ρ σ
            else 0 := by
  rw [connectedPartitionCoefficient]
  congr 1
  apply Finset.sum_congr rfl
  intro ρ hρmem
  apply Finset.sum_congr rfl
  intro σ hσmem
  by_cases hconn : PartitionPairConnected ρ σ
  · by_cases hgood : NoSingletonBlocks ρ ∧ NoSingletonBlocks σ
    · simp [hconn, hgood]
    · rw [partitionContraction_eq_zero_of_not_noSingleton E hrow hcol ρ σ hgood]
      simp [hconn, hgood]
  · simp [hconn]

/-- The degree-one connected coefficient vanishes under the zero-column-sum
hypothesis. -/
theorem connectedPartitionCoefficient_one_eq_zero {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (hcol : ∀ j, ∑ i, E i j = 0) :
    connectedPartitionCoefficient E 1 = 0 := by
  classical
  rw [connectedPartitionCoefficient]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul]
  apply Finset.sum_eq_zero
  intro ρ _
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs with hconn
  · have hpart : (partitionBlock ρ (0 : Fin 1)).1 =
        (Finset.univ : Finset (Fin 1)) := by
      apply Finset.eq_univ_of_forall
      intro q
      have hq : q = 0 := Subsingleton.elim _ _
      subst q
      exact partitionBlock_mem ρ 0
    have hcard : (partitionBlock ρ (0 : Fin 1)).1.card = 1 := by
      rw [hpart]
      simp
    rw [partitionContraction_eq_zero_of_left_singleton E hcol ρ σ
      (partitionBlock ρ 0) hcard]
    ring
  · rfl

theorem indiscreteLabelPartition_parts (r : ℕ) (hr : 0 < r) :
    (indiscreteLabelPartition r hr).parts =
      {(Finset.univ : Finset (Fin r))} := by
  simp [indiscreteLabelPartition]

/-- Functions on the single block of the indiscrete partition are just
single labels. -/
def indiscreteLabelingEquiv (n r : ℕ) (hr : 0 < r) :
    (↥(indiscreteLabelPartition r hr).parts → Fin n) ≃ Fin n where
  toFun f := f ⟨Finset.univ, by simp [indiscreteLabelPartition_parts]⟩
  invFun x := fun _ ↦ x
  left_inv f := by
    funext B
    apply congrArg f
    apply Subtype.ext
    have hmem : B.1 ∈
        ({(Finset.univ : Finset (Fin r))} : Finset (Finset (Fin r))) := by
      simpa only [indiscreteLabelPartition_parts] using B.2
    exact (Finset.mem_singleton.mp hmem).symm
  right_inv _ := rfl

theorem partitionBlock_indiscrete {r : ℕ} (hr : 0 < r) (l : Fin r) :
    partitionBlock (indiscreteLabelPartition r hr) l =
      ⟨Finset.univ, by simp [indiscreteLabelPartition_parts]⟩ := by
  apply Subtype.ext
  have hmem : l ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ l
  exact (indiscreteLabelPartition r hr).part_eq_of_mem
    (by simp [indiscreteLabelPartition_parts]) hmem

/-- The one-block contraction is the sum of entrywise `r`th powers. -/
theorem partitionContraction_indiscrete {n r : ℕ} (hr : 0 < r)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    partitionContraction E (indiscreteLabelPartition r hr)
        (indiscreteLabelPartition r hr) =
      ∑ i : Fin n, ∑ j : Fin n, E i j ^ r := by
  classical
  rw [partitionContraction]
  calc
    (∑ α : ↥(indiscreteLabelPartition r hr).parts → Fin n,
        ∑ β : ↥(indiscreteLabelPartition r hr).parts → Fin n,
          ∏ l : Fin r,
            E (α (partitionBlock (indiscreteLabelPartition r hr) l))
              (β (partitionBlock (indiscreteLabelPartition r hr) l))) =
      ∑ i : Fin n,
        ∑ β : ↥(indiscreteLabelPartition r hr).parts → Fin n,
          ∏ l : Fin r, E i
            (β (partitionBlock (indiscreteLabelPartition r hr) l)) := by
      apply Fintype.sum_equiv (indiscreteLabelingEquiv n r hr)
      intro α
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.prod_congr rfl
      intro l _
      rw [partitionBlock_indiscrete]
      rfl
    _ = ∑ i : Fin n, ∑ j : Fin n, ∏ _l : Fin r, E i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Fintype.sum_equiv (indiscreteLabelingEquiv n r hr)
      intro β
      apply Finset.prod_congr rfl
      intro l _
      rw [partitionBlock_indiscrete]
      rfl
    _ = _ := by simp

/-- A partition containing the whole label set as a block is the indiscrete
partition. -/
theorem labelPartition_eq_indiscrete_of_block_eq_univ {r : ℕ} (hr : 0 < r)
    (P : LabelPartition r) (B : ↥P.parts)
    (hB : B.1 = (Finset.univ : Finset (Fin r))) :
    P = indiscreteLabelPartition r hr := by
  apply Finpartition.ext
  rw [indiscreteLabelPartition_parts]
  ext C
  constructor
  · intro hC
    obtain ⟨l, hlC⟩ := P.nonempty_of_mem_parts hC
    have hlB : l ∈ B.1 := by rw [hB]; simp
    have hCB : C = B.1 := P.eq_of_mem_parts hC B.2 hlC hlB
    simp [hCB, hB]
  · intro hC
    have hCuniv : C = (Finset.univ : Finset (Fin r)) := by
      simpa using hC
    simpa only [hCuniv, hB] using B.2

/-- For two labels, every partition is indiscrete or has a singleton block. -/
theorem labelPartition_two_eq_indiscrete_or_has_singleton
    (P : LabelPartition 2) :
    P = indiscreteLabelPartition 2 (by omega) ∨
      ∃ B : ↥P.parts, B.1.card = 1 := by
  let B := partitionBlock P (0 : Fin 2)
  have hBpos : 0 < B.1.card :=
    (P.nonempty_of_mem_parts B.2).card_pos
  have hBle : B.1.card ≤ 2 := by
    calc
      B.1.card ≤ (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card (P.le B.2)
      _ = 2 := by simp
  have hcases : B.1.card = 1 ∨ B.1.card = 2 := by omega
  rcases hcases with hcard | hcard
  · exact Or.inr ⟨B, hcard⟩
  · left
    apply labelPartition_eq_indiscrete_of_block_eq_univ (by omega) P B
    apply Finset.eq_of_subset_of_card_le (P.le B.2)
    simp [hcard]

/-- For three labels, every partition is indiscrete or has a singleton
block.  In the only nontrivial case, a two-element block leaves a unique
label whose block must be a singleton. -/
theorem labelPartition_three_eq_indiscrete_or_has_singleton
    (P : LabelPartition 3) :
    P = indiscreteLabelPartition 3 (by omega) ∨
      ∃ B : ↥P.parts, B.1.card = 1 := by
  let B := partitionBlock P (0 : Fin 3)
  have hBpos : 0 < B.1.card :=
    (P.nonempty_of_mem_parts B.2).card_pos
  have hBle : B.1.card ≤ 3 := by
    calc
      B.1.card ≤ (Finset.univ : Finset (Fin 3)).card :=
        Finset.card_le_card (P.le B.2)
      _ = 3 := by simp
  have hcases : B.1.card = 1 ∨ B.1.card = 2 ∨ B.1.card = 3 := by
    omega
  rcases hcases with hcard | hcard | hcard
  · exact Or.inr ⟨B, hcard⟩
  · right
    have hex : ∃ l : Fin 3, l ∉ B.1 := by
      by_contra h
      push_neg at h
      have hBuniv : B.1 = (Finset.univ : Finset (Fin 3)) :=
        Finset.eq_univ_of_forall h
      have : B.1.card = 3 := by simp [hBuniv]
      omega
    obtain ⟨l, hlB⟩ := hex
    let C := partitionBlock P l
    have hCsub : C.1 ⊆ (Finset.univ : Finset (Fin 3)) \ B.1 := by
      intro x hxC
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hxB
      have hCB : C.1 = B.1 :=
        P.eq_of_mem_parts C.2 B.2 hxC hxB
      apply hlB
      rw [← hCB]
      exact partitionBlock_mem P l
    have hCle : C.1.card ≤ 1 := by
      calc
        C.1.card ≤ ((Finset.univ : Finset (Fin 3)) \ B.1).card :=
          Finset.card_le_card hCsub
        _ = 1 := by
          rw [Finset.card_sdiff_of_subset (P.le B.2)]
          simp [hcard]
    have hCpos : 0 < C.1.card :=
      (P.nonempty_of_mem_parts C.2).card_pos
    exact ⟨C, by omega⟩
  · left
    apply labelPartition_eq_indiscrete_of_block_eq_univ (by omega) P B
    apply Finset.eq_of_subset_of_card_le (P.le B.2)
    simp [hcard]

/-- The incidence graph of two indiscrete partitions is a single edge, hence
connected. -/
theorem partitionPairConnected_indiscrete {r : ℕ} (hr : 0 < r) :
    PartitionPairConnected (indiscreteLabelPartition r hr)
      (indiscreteLabelPartition r hr) := by
  rw [PartitionPairConnected,
    SimpleGraph.connected_iff_exists_forall_reachable]
  let L : ↥(indiscreteLabelPartition r hr).parts :=
    ⟨Finset.univ, by simp [indiscreteLabelPartition_parts]⟩
  refine ⟨Sum.inl L, ?_⟩
  intro w
  cases w with
  | inl A =>
      have hAL : A = L := by
        apply Subtype.ext
        have hmem : A.1 ∈
            ({(Finset.univ : Finset (Fin r))} : Finset (Finset (Fin r))) := by
          simpa only [indiscreteLabelPartition_parts] using A.2
        exact Finset.mem_singleton.mp hmem
      rw [hAL]
  | inr B =>
      have hBL : B = L := by
        apply Subtype.ext
        have hmem : B.1 ∈
            ({(Finset.univ : Finset (Fin r))} : Finset (Finset (Fin r))) := by
          simpa only [indiscreteLabelPartition_parts] using B.2
        exact Finset.mem_singleton.mp hmem
      rw [hBL]
      have hblock :
          partitionBlock (indiscreteLabelPartition r hr) ⟨0, hr⟩ = L := by
        simpa only [L] using partitionBlock_indiscrete hr ⟨0, hr⟩
      simpa only [hblock] using (partition_blocks_adj
          (indiscreteLabelPartition r hr)
          (indiscreteLabelPartition r hr) ⟨0, hr⟩).reachable

/-- The Möbius weight of the indiscrete partition. -/
theorem partitionMobius_indiscrete {r : ℕ} (hr : 0 < r) :
    partitionMobius (indiscreteLabelPartition r hr) =
      (-1 : ℤ) ^ (r - 1) * (r - 1).factorial := by
  classical
  rw [partitionMobius]
  let L : ↥(indiscreteLabelPartition r hr).parts :=
    ⟨Finset.univ, by simp [indiscreteLabelPartition_parts]⟩
  have huniv :
      (Finset.univ : Finset (↥(indiscreteLabelPartition r hr).parts)) =
        {L} := by
    ext B
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    have hmem : B.1 ∈
        ({(Finset.univ : Finset (Fin r))} : Finset (Finset (Fin r))) := by
      simpa only [indiscreteLabelPartition_parts] using B.2
    exact Finset.mem_singleton.mp hmem
  change (∏ B ∈ (Finset.univ :
      Finset (↥(indiscreteLabelPartition r hr).parts)),
      (-1 : ℤ) ^ (B.1.card - 1) * (B.1.card - 1).factorial) = _
  rw [huniv]
  simp [L]

/-- The quadratic connected coefficient is exactly one half of the squared
Frobenius norm when both line sums vanish. -/
theorem connectedPartitionCoefficient_two {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    connectedPartitionCoefficient E 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, E i j ^ 2 := by
  classical
  rw [connectedPartitionCoefficient]
  have houter :
      (∑ ρ : LabelPartition 2,
        ∑ σ : LabelPartition 2,
          if PartitionPairConnected ρ σ then
            (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
              partitionContraction E ρ σ
          else 0) =
        ∑ σ : LabelPartition 2,
          if PartitionPairConnected (indiscreteLabelPartition 2 (by omega)) σ then
            (partitionMobius (indiscreteLabelPartition 2 (by omega)) : ℝ) *
              (partitionMobius σ : ℝ) *
                partitionContraction E (indiscreteLabelPartition 2 (by omega)) σ
          else 0 := by
    apply Fintype.sum_eq_single (indiscreteLabelPartition 2 (by omega))
    · intro ρ hρ
      obtain hdisc | ⟨B, hB⟩ :=
        labelPartition_two_eq_indiscrete_or_has_singleton ρ
      · exact (hρ hdisc).elim
      · apply Finset.sum_eq_zero
        intro σ _
        split_ifs
        · rw [partitionContraction_eq_zero_of_left_singleton E hcol ρ σ B hB]
          ring
        · rfl
  rw [houter]
  have hinner :
      (∑ σ : LabelPartition 2,
        if PartitionPairConnected (indiscreteLabelPartition 2 (by omega)) σ then
          (partitionMobius (indiscreteLabelPartition 2 (by omega)) : ℝ) *
            (partitionMobius σ : ℝ) *
              partitionContraction E (indiscreteLabelPartition 2 (by omega)) σ
        else 0) =
      (partitionMobius (indiscreteLabelPartition 2 (by omega)) : ℝ) *
        (partitionMobius (indiscreteLabelPartition 2 (by omega)) : ℝ) *
          partitionContraction E (indiscreteLabelPartition 2 (by omega))
            (indiscreteLabelPartition 2 (by omega)) := by
    refine (Fintype.sum_eq_single
      (indiscreteLabelPartition 2 (by omega)) ?_).trans ?_
    · intro σ hσ
      obtain hdisc | ⟨B, hB⟩ :=
        labelPartition_two_eq_indiscrete_or_has_singleton σ
      · exact (hσ hdisc).elim
      · split_ifs
        · rw [partitionContraction_eq_zero_of_right_singleton E hrow
            (indiscreteLabelPartition 2 (by omega)) σ B hB]
          ring
        · rfl
    · simp [partitionPairConnected_indiscrete]
  rw [hinner, partitionMobius_indiscrete,
    partitionContraction_indiscrete]
  norm_num

/-- The cubic connected coefficient is exactly two thirds of the entrywise
cubic sum when both line sums vanish. -/
theorem connectedPartitionCoefficient_three {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    connectedPartitionCoefficient E 3 =
      (2 / 3 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, E i j ^ 3 := by
  classical
  rw [connectedPartitionCoefficient]
  have houter :
      (∑ ρ : LabelPartition 3,
        ∑ σ : LabelPartition 3,
          if PartitionPairConnected ρ σ then
            (partitionMobius ρ : ℝ) * (partitionMobius σ : ℝ) *
              partitionContraction E ρ σ
          else 0) =
        ∑ σ : LabelPartition 3,
          if PartitionPairConnected (indiscreteLabelPartition 3 (by omega)) σ then
            (partitionMobius (indiscreteLabelPartition 3 (by omega)) : ℝ) *
              (partitionMobius σ : ℝ) *
                partitionContraction E (indiscreteLabelPartition 3 (by omega)) σ
          else 0 := by
    apply Fintype.sum_eq_single (indiscreteLabelPartition 3 (by omega))
    · intro ρ hρ
      obtain hdisc | ⟨B, hB⟩ :=
        labelPartition_three_eq_indiscrete_or_has_singleton ρ
      · exact (hρ hdisc).elim
      · apply Finset.sum_eq_zero
        intro σ _
        split_ifs
        · rw [partitionContraction_eq_zero_of_left_singleton E hcol ρ σ B hB]
          ring
        · rfl
  rw [houter]
  have hinner :
      (∑ σ : LabelPartition 3,
        if PartitionPairConnected (indiscreteLabelPartition 3 (by omega)) σ then
          (partitionMobius (indiscreteLabelPartition 3 (by omega)) : ℝ) *
            (partitionMobius σ : ℝ) *
              partitionContraction E (indiscreteLabelPartition 3 (by omega)) σ
        else 0) =
      (partitionMobius (indiscreteLabelPartition 3 (by omega)) : ℝ) *
        (partitionMobius (indiscreteLabelPartition 3 (by omega)) : ℝ) *
          partitionContraction E (indiscreteLabelPartition 3 (by omega))
            (indiscreteLabelPartition 3 (by omega)) := by
    refine (Fintype.sum_eq_single
      (indiscreteLabelPartition 3 (by omega)) ?_).trans ?_
    · intro σ hσ
      obtain hdisc | ⟨B, hB⟩ :=
        labelPartition_three_eq_indiscrete_or_has_singleton σ
      · exact (hσ hdisc).elim
      · split_ifs
        · rw [partitionContraction_eq_zero_of_right_singleton E hrow
            (indiscreteLabelPartition 3 (by omega)) σ B hB]
          ring
        · rfl
    · simp [partitionPairConnected_indiscrete]
  rw [hinner, partitionMobius_indiscrete,
    partitionContraction_indiscrete]
  norm_num
  ring

end LatinRectangles
