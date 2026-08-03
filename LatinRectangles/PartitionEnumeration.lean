import LatinRectangles.Cluster
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Ordered encodings of finite label partitions

Ordering the blocks of a partition turns it into a surjective map from the
label set to the block indices.  We only need the injective half of this
correspondence: it gives a direct factorially normalised upper bound for the
number of partitions with a prescribed number of blocks.
-/

namespace LatinRectangles

/-- A label partition together with an ordering of all of its blocks. -/
abbrev OrderedLabelPartition (r p : ℕ) :=
  Σ P : LabelPartition r, Fin p ≃ ↥P.parts

/-- The block index of each label in an ordered partition. -/
def orderedPartitionCode {r p : ℕ} (Q : OrderedLabelPartition r p) :
    Fin r → Fin p :=
  fun l ↦ Q.2.symm (partitionBlock Q.1 l)

theorem orderedPartitionCode_surjective {r p : ℕ}
    (Q : OrderedLabelPartition r p) :
    Function.Surjective (orderedPartitionCode Q) := by
  intro i
  let B : ↥Q.1.parts := Q.2 i
  obtain ⟨l, hl⟩ := Q.1.nonempty_of_mem_parts B.2
  refine ⟨l, ?_⟩
  rw [orderedPartitionCode,
    partitionBlock_eq_of_mem Q.1 l B hl, Equiv.symm_apply_apply]

theorem orderedPartitionCode_eq_iff_same_part {r p : ℕ}
    (Q : OrderedLabelPartition r p) (a b : Fin r) :
    orderedPartitionCode Q a = orderedPartitionCode Q b ↔
      partitionBlock Q.1 a = partitionBlock Q.1 b := by
  exact Q.2.symm.injective.eq_iff

/-- The ordered block code loses no information. -/
theorem orderedPartitionCode_injective {r p : ℕ} :
    Function.Injective
      (orderedPartitionCode : OrderedLabelPartition r p → (Fin r → Fin p)) := by
  classical
  rintro ⟨P, e⟩ ⟨Q, d⟩ hcode
  have hparts : P.parts = Q.parts := by
    ext B
    constructor
    · intro hBP
      obtain ⟨l, hlB⟩ := P.nonempty_of_mem_parts hBP
      have hBpart : partitionBlock P l = ⟨B, hBP⟩ :=
        partitionBlock_eq_of_mem P l ⟨B, hBP⟩ hlB
      have hset : B = (partitionBlock Q l).1 := by
        apply Finset.ext
        intro m
        have hmP : m ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ m
        have hlP : l ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ l
        have hmQ : m ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ m
        have hlQ : l ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ l
        calc
          m ∈ B ↔ m ∈ (partitionBlock P l).1 := by rw [hBpart]
          _ ↔ P.part m = P.part l :=
            P.mem_part_iff_part_eq_part hmP hlP
          _ ↔ partitionBlock P m = partitionBlock P l := by
            constructor <;> intro h
            · exact Subtype.ext h
            · exact congrArg Subtype.val h
          _ ↔ orderedPartitionCode ⟨P, e⟩ m =
                orderedPartitionCode ⟨P, e⟩ l :=
            (orderedPartitionCode_eq_iff_same_part ⟨P, e⟩ m l).symm
          _ ↔ orderedPartitionCode ⟨Q, d⟩ m =
                orderedPartitionCode ⟨Q, d⟩ l := by rw [hcode]
          _ ↔ partitionBlock Q m = partitionBlock Q l :=
            orderedPartitionCode_eq_iff_same_part ⟨Q, d⟩ m l
          _ ↔ Q.part m = Q.part l := by
            constructor <;> intro h
            · exact congrArg Subtype.val h
            · exact Subtype.ext h
          _ ↔ m ∈ (partitionBlock Q l).1 :=
            (Q.mem_part_iff_part_eq_part hmQ hlQ).symm
      rw [hset]
      exact (partitionBlock Q l).2
    · intro hBQ
      obtain ⟨l, hlB⟩ := Q.nonempty_of_mem_parts hBQ
      have hBpart : partitionBlock Q l = ⟨B, hBQ⟩ :=
        partitionBlock_eq_of_mem Q l ⟨B, hBQ⟩ hlB
      have hset : B = (partitionBlock P l).1 := by
        apply Finset.ext
        intro m
        have hmP : m ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ m
        have hlP : l ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ l
        have hmQ : m ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ m
        have hlQ : l ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ l
        calc
          m ∈ B ↔ m ∈ (partitionBlock Q l).1 := by rw [hBpart]
          _ ↔ Q.part m = Q.part l :=
            Q.mem_part_iff_part_eq_part hmQ hlQ
          _ ↔ partitionBlock Q m = partitionBlock Q l := by
            constructor <;> intro h
            · exact Subtype.ext h
            · exact congrArg Subtype.val h
          _ ↔ orderedPartitionCode ⟨Q, d⟩ m =
                orderedPartitionCode ⟨Q, d⟩ l :=
            (orderedPartitionCode_eq_iff_same_part ⟨Q, d⟩ m l).symm
          _ ↔ orderedPartitionCode ⟨P, e⟩ m =
                orderedPartitionCode ⟨P, e⟩ l := by rw [hcode]
          _ ↔ partitionBlock P m = partitionBlock P l :=
            orderedPartitionCode_eq_iff_same_part ⟨P, e⟩ m l
          _ ↔ P.part m = P.part l := by
            constructor <;> intro h
            · exact congrArg Subtype.val h
            · exact Subtype.ext h
          _ ↔ m ∈ (partitionBlock P l).1 :=
            (P.mem_part_iff_part_eq_part hmP hlP).symm
      rw [hset]
      exact (partitionBlock P l).2
  have hPQ : P = Q := Finpartition.ext hparts
  subst Q
  have hed : e.symm = d.symm := by
    apply Equiv.ext
    intro B
    obtain ⟨l, hl⟩ := P.nonempty_of_mem_parts B.2
    have hblock : partitionBlock P l = B :=
      partitionBlock_eq_of_mem P l B hl
    have happ := congrFun hcode l
    simpa only [orderedPartitionCode, hblock] using happ
  have : e = d := by
    calc
      e = e.symm.symm := by simp
      _ = d.symm.symm := congrArg Equiv.symm hed
      _ = d := by simp
  subst d
  rfl

/-- There are at most `p^r / p!` partitions of `r` labels with `p` blocks,
stated without division so it remains valid over the naturals. -/
theorem factorial_mul_card_partitions_with_card_le (r p : ℕ) :
    p.factorial *
        Fintype.card {P : LabelPartition r // Fintype.card ↥P.parts = p} ≤
      p ^ r := by
  classical
  let A := {P : LabelPartition r // Fintype.card ↥P.parts = p}
  let B := OrderedLabelPartition r p
  have hcardB : Fintype.card B =
      p.factorial * Fintype.card A := by
    rw [Fintype.card_sigma]
    calc
      (∑ P : LabelPartition r, Fintype.card (Fin p ≃ ↥P.parts)) =
          ∑ P : LabelPartition r,
            if Fintype.card ↥P.parts = p then p.factorial else 0 := by
        apply Finset.sum_congr rfl
        intro P hP
        by_cases hc : Fintype.card ↥P.parts = p
        · rw [if_pos hc]
          let e₀ : Fin p ≃ ↥P.parts :=
            (finCongr hc).symm.trans (Fintype.equivFin ↥P.parts).symm
          let F : (Fin p ≃ ↥P.parts) ≃ Equiv.Perm (Fin p) := {
            toFun := fun e ↦ e.trans e₀.symm
            invFun := fun u ↦ u.trans e₀
            left_inv := by intro e; ext i; simp
            right_inv := by intro u; ext i; simp }
          calc
            Fintype.card (Fin p ≃ ↥P.parts) =
                Fintype.card (Equiv.Perm (Fin p)) := Fintype.card_congr F
            _ = p.factorial := by simpa using
              (Fintype.card_perm (α := Fin p))
        · rw [if_neg hc]
          apply Fintype.card_eq_zero_iff.mpr
          exact ⟨fun e ↦ hc (by
            simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm)⟩
      _ = p.factorial * Fintype.card A := by
        rw [Fintype.card_subtype]
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro P hP
        by_cases hc : Fintype.card ↥P.parts = p <;> simp [hc]
  have hinj : Function.Injective
      (orderedPartitionCode : B → (Fin r → Fin p)) :=
    orderedPartitionCode_injective
  rw [← hcardB]
  simpa only [B, Fintype.card_fun, Fintype.card_fin] using
    (Fintype.card_le_of_injective _ hinj)

end LatinRectangles
