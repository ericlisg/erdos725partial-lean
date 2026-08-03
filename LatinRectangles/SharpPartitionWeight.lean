import LatinRectangles.PartitionPairWeight
import LatinRectangles.MomentCumulant
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The sharp factorial partition-pair estimate

This module supplies the coefficientwise estimate used in the paper.  The
proof starts from the pointed-block decomposition of a finite partition and
keeps both the number of blocks and the no-singleton condition explicit.
-/

open scoped BigOperators

namespace LatinRectangles

/-- A no-singleton condition for a partition of an arbitrary finite set. -/
def FinpartitionNoSingleton {V : Type*} [DecidableEq V] {s : Finset V}
    (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, 2 ≤ B.card

/-- The absolute partition-lattice Möbius weight for an arbitrary finite
ground set. -/
noncomputable def finpartitionMobiusMagnitude {V : Type*} [DecidableEq V]
    {s : Finset V} (P : Finpartition s) : ℝ :=
  finpartitionWeight (fun m => ((m - 1).factorial : ℝ)) P

/-- Total Möbius magnitude of no-singleton partitions of `s` with `p`
blocks. -/
noncomputable def restrictedFinpartitionMobiusWeight {V : Type*}
    [DecidableEq V] (s : Finset V) (p : ℕ) : ℝ :=
  by
    classical
    exact ∑ P : Finpartition s,
      if FinpartitionNoSingleton P ∧ P.parts.card = p then
        finpartitionMobiusMagnitude P else 0

theorem restrictedFinpartitionMobiusWeight_nonneg {V : Type*}
    [Fintype V] [DecidableEq V] (s : Finset V) (p : ℕ) :
    0 ≤ restrictedFinpartitionMobiusWeight s p := by
  classical
  apply Finset.sum_nonneg
  intro P hP
  split_ifs
  · unfold finpartitionMobiusMagnitude finpartitionWeight
    positivity
  · positivity

private theorem pointedBlock_not_mem_complement_parts {V : Type*}
    [Fintype V] [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    d.1.1 ∉ d.2.parts := by
  intro hmem
  have hsub := d.2.le hmem
  have hvcomp : v ∈ (Finset.univ : Finset V) \ d.1.1 := hsub d.1.2
  exact (Finset.mem_sdiff.mp hvcomp).2 d.1.2

private theorem finpartitionNoSingleton_reassemble_iff {V : Type*}
    [Fintype V] [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    FinpartitionNoSingleton (reassemblePointedPartition v d) ↔
      2 ≤ d.1.1.card ∧ FinpartitionNoSingleton d.2 := by
  rw [FinpartitionNoSingleton, FinpartitionNoSingleton,
    reassemblePointedPartition_parts]
  constructor
  · intro h
    exact ⟨h d.1.1 (Finset.mem_insert_self _ _),
      fun B hB => h B (Finset.mem_insert_of_mem hB)⟩
  · rintro ⟨hroot, hrest⟩ B hB
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB
    · exact hroot
    · exact hrest B hB

private theorem card_parts_reassemble {V : Type*}
    [Fintype V] [DecidableEq V] (v : V) (d : PointedPartitionData V v) :
    (reassemblePointedPartition v d).parts.card = d.2.parts.card + 1 := by
  rw [reassemblePointedPartition_parts,
    Finset.card_insert_of_notMem (pointedBlock_not_mem_complement_parts v d)]

/-- Pointed-block recurrence with the block count and no-singleton condition
retained. -/
theorem restrictedFinpartitionMobiusWeight_succ {V : Type*}
    [Fintype V] [DecidableEq V] (s : Finset V) (v : V) (hv : v ∈ s)
    (p : ℕ) :
    restrictedFinpartitionMobiusWeight s (p + 1) =
      ∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
        if 2 ≤ B.1.card then
          ((B.1.card - 1).factorial : ℝ) *
            restrictedFinpartitionMobiusWeight (s \ B.1) p
        else 0 := by
  classical
  rw [restrictedFinpartitionMobiusWeight]
  calc
    (∑ P : Finpartition s,
        if FinpartitionNoSingleton P ∧ P.parts.card = p + 1 then
          finpartitionMobiusMagnitude P else 0) =
        ∑ d : PointedFinpartitionData s v,
          if FinpartitionNoSingleton (reassembleFinpartition s v d) ∧
              (reassembleFinpartition s v d).parts.card = p + 1 then
            finpartitionMobiusMagnitude (reassembleFinpartition s v d) else 0 := by
      apply Fintype.sum_equiv (pointedFinpartitionEquiv s v hv)
      intro P
      have hP := (pointedFinpartitionEquiv s v hv).left_inv P
      change reassembleFinpartition s v
          ((pointedFinpartitionEquiv s v hv) P) = P at hP
      rw [hP]
    _ = ∑ B : {B : Finset V // v ∈ B ∧ B ⊆ s},
        ∑ Q : Finpartition (s \ B.1),
          if FinpartitionNoSingleton (reassembleFinpartition s v ⟨B, Q⟩) ∧
              (reassembleFinpartition s v ⟨B, Q⟩).parts.card = p + 1 then
            finpartitionMobiusMagnitude (reassembleFinpartition s v ⟨B, Q⟩)
          else 0 := by rw [Fintype.sum_sigma]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B hB
      by_cases hBtwo : 2 ≤ B.1.card
      · rw [if_pos hBtwo, restrictedFinpartitionMobiusWeight,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Q hQ
        have hnot : B.1 ∉ Q.parts := by
          intro hmem
          have hsub := Q.le hmem
          have hvcomp : v ∈ s \ B.1 := hsub B.2.1
          exact (Finset.mem_sdiff.mp hvcomp).2 B.2.1
        have hparts : (reassembleFinpartition s v ⟨B, Q⟩).parts =
            insert B.1 Q.parts := reassembleFinpartition_parts s v ⟨B, Q⟩
        have hns : FinpartitionNoSingleton
              (reassembleFinpartition s v ⟨B, Q⟩) ↔
            FinpartitionNoSingleton Q := by
          rw [FinpartitionNoSingleton, FinpartitionNoSingleton, hparts]
          constructor
          · intro h C hC
            exact h C (Finset.mem_insert_of_mem hC)
          · intro h C hC
            rw [Finset.mem_insert] at hC
            rcases hC with rfl | hC
            · exact hBtwo
            · exact h C hC
        have hcard : (reassembleFinpartition s v ⟨B, Q⟩).parts.card =
            Q.parts.card + 1 := by
          rw [hparts, Finset.card_insert_of_notMem hnot]
        have hweight : finpartitionMobiusMagnitude
              (reassembleFinpartition s v ⟨B, Q⟩) =
            ((B.1.card - 1).factorial : ℝ) *
              finpartitionMobiusMagnitude Q := by
          exact finpartitionWeight_reassembleFinpartition
            (fun m => ((m - 1).factorial : ℝ)) s v ⟨B, Q⟩
        rw [hns, hcard, hweight]
        by_cases hQgood : FinpartitionNoSingleton Q ∧ Q.parts.card = p
        · simp [hQgood]
        · simp [hQgood]
      · rw [if_neg hBtwo]
        apply Finset.sum_eq_zero
        intro Q hQ
        have hparts : (reassembleFinpartition s v ⟨B, Q⟩).parts =
            insert B.1 Q.parts := reassembleFinpartition_parts s v ⟨B, Q⟩
        have hnons : ¬FinpartitionNoSingleton
            (reassembleFinpartition s v ⟨B, Q⟩) := by
          intro h
          exact hBtwo (h B.1 (by rw [hparts]; exact Finset.mem_insert_self _ _))
        simp [hnons]

theorem two_mul_card_parts_le_of_finpartitionNoSingleton {V : Type*}
    [Fintype V] [DecidableEq V] {s : Finset V} (P : Finpartition s)
    (hP : FinpartitionNoSingleton P) :
    2 * P.parts.card ≤ s.card := by
  have hsum : ∑ B ∈ P.parts, 2 ≤ ∑ B ∈ P.parts, B.card := by
    exact Finset.sum_le_sum fun B hB => hP B hB
  rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm,
    P.sum_card_parts] at hsum
  exact hsum

theorem restrictedFinpartitionMobiusWeight_eq_zero_of_lt_two_mul
    {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V} {p : ℕ}
    (hsp : s.card < 2 * p) :
    restrictedFinpartitionMobiusWeight s p = 0 := by
  classical
  rw [restrictedFinpartitionMobiusWeight]
  apply Finset.sum_eq_zero
  intro P hP
  by_cases hgood : FinpartitionNoSingleton P ∧ P.parts.card = p
  · have hle := two_mul_card_parts_le_of_finpartitionNoSingleton P hgood.1
    rw [hgood.2] at hle
    omega
  · simp [hgood]

theorem restrictedFinpartitionMobiusWeight_zero_of_nonempty
    {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V}
    (hs : s.Nonempty) :
    restrictedFinpartitionMobiusWeight s 0 = 0 := by
  classical
  rw [restrictedFinpartitionMobiusWeight]
  apply Finset.sum_eq_zero
  intro P hP
  have hparts : P.parts.card ≠ 0 := by
    intro hzero
    rw [Finset.card_eq_zero, Finpartition.parts_eq_empty_iff] at hzero
    exact hs.ne_empty hzero
  simp [hparts]

@[simp] theorem restrictedFinpartitionMobiusWeight_empty_zero
    {V : Type*} [Fintype V] [DecidableEq V] :
    restrictedFinpartitionMobiusWeight (∅ : Finset V) 0 = 1 := by
  classical
  rw [restrictedFinpartitionMobiusWeight]
  let P0 : Finpartition (∅ : Finset V) := ⊤
  letI : Unique (Finpartition (∅ : Finset V)) := {
    default := P0
    uniq := fun P => by
      apply Finpartition.ext
      rw [Finpartition.parts_eq_empty_iff.mpr rfl,
        Finpartition.parts_eq_empty_iff.mpr rfl] }
  rw [Fintype.sum_unique]
  have hparts : P0.parts = ∅ := by
    exact Finpartition.parts_eq_empty_iff.mpr rfl
  have hns : FinpartitionNoSingleton P0 := by
    intro B hB
    rw [hparts] at hB
    simp at hB
  change (if FinpartitionNoSingleton P0 ∧ P0.parts.card = 0 then
      finpartitionMobiusMagnitude P0 else 0) = 1
  rw [if_pos ⟨hns, by rw [hparts]; simp⟩]
  simp [finpartitionMobiusMagnitude, finpartitionWeight, hparts]

/-- The pointed recurrence expressed as a sum over subsets of the labels
other than the distinguished point. -/
theorem restrictedFinpartitionMobiusWeight_succ_eq_powerset {V : Type*}
    [Fintype V] [DecidableEq V] (s : Finset V) (v : V) (hv : v ∈ s)
    (p : ℕ) :
    restrictedFinpartitionMobiusWeight s (p + 1) =
      ∑ A : ↥(s.erase v).powerset,
        if 1 ≤ A.1.card then
          (A.1.card.factorial : ℝ) *
            restrictedFinpartitionMobiusWeight (s \ insert v A.1) p
        else 0 := by
  classical
  rw [restrictedFinpartitionMobiusWeight_succ s v hv p]
  apply Fintype.sum_equiv (pointedBlockEquivPowerset s v hv)
  intro B
  let A := (pointedBlockEquivPowerset s v hv) B
  have hA : A.1 ⊆ s.erase v := Finset.mem_powerset.mp A.2
  have hvA : v ∉ A.1 := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
  have hcard : (insert v A.1).card = A.1.card + 1 :=
    Finset.card_insert_of_notMem hvA
  change (if 2 ≤ B.1.card then
      ((B.1.card - 1).factorial : ℝ) *
        restrictedFinpartitionMobiusWeight (s \ B.1) p else 0) = _
  have hB : B.1 = insert v A.1 := by
    exact (congrArg Subtype.val
      ((pointedBlockEquivPowerset s v hv).symm_apply_apply B)).symm
  change (if 2 ≤ B.1.card then
      ((B.1.card - 1).factorial : ℝ) *
        restrictedFinpartitionMobiusWeight (s \ B.1) p else 0) =
    (if 1 ≤ A.1.card then
      (A.1.card.factorial : ℝ) *
        restrictedFinpartitionMobiusWeight (s \ insert v A.1) p else 0)
  rw [hB, hcard]
  simp only [Nat.add_sub_cancel]
  by_cases hApos : 1 ≤ A.1.card <;> simp [hApos]

/-- Summing a function over all subsets is bounded by summing a
cardinality-only majorant with binomial multiplicities. -/
theorem sum_powerset_le_sum_choose {V : Type*} [DecidableEq V]
    (t : Finset V) (f : Finset V → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ A ⊆ t, f A ≤ g A.card) :
    ∑ A ∈ t.powerset, f A ≤
      ∑ k ∈ Finset.range (t.card + 1), (t.card.choose k : ℝ) * g k := by
  classical
  rw [t.powerset_card_disjiUnion, Finset.sum_disjiUnion]
  apply Finset.sum_le_sum
  intro k hk
  calc
    ∑ A ∈ t.powersetCard k, f A ≤
        ∑ _A ∈ t.powersetCard k, g k := by
      apply Finset.sum_le_sum
      intro A hA
      have hmem := Finset.mem_powersetCard.mp hA
      simpa only [hmem.2] using hfg A hmem.1
    _ = (t.card.choose k : ℝ) * g k := by
      rw [← Finset.card_powersetCard]
      simp

/-- A finite exponential sum bound in precisely the form needed by the
coefficient argument. -/
theorem pow_div_factorial_partial_sum_le {r a : ℕ} (ha : a < r) :
    (∑ b ∈ Finset.range (a + 1),
        (r : ℝ) ^ b / (b.factorial : ℝ)) ≤
      (r : ℝ) ^ (a + 1) /
        ((r - a : ℕ) * a.factorial : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hratio0 : 0 ≤ (a : ℝ) / r := by positivity
  have hratio1 : (a : ℝ) / r < 1 := by
    exact (div_lt_one hr0).2 (by exact_mod_cast ha)
  have hterm : ∀ b ∈ Finset.range (a + 1),
      (r : ℝ) ^ b / (b.factorial : ℝ) ≤
        ((r : ℝ) ^ a / (a.factorial : ℝ)) *
          ((a : ℝ) / r) ^ (a - b) := by
    intro b hb
    have hba : b ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hdesc : a.descFactorial (a - b) ≤ a ^ (a - b) :=
      Nat.descFactorial_le_pow _ _
    have hfact : b.factorial * a.descFactorial (a - b) = a.factorial := by
      have hab : a - (a - b) = b := by omega
      calc
        b.factorial * a.descFactorial (a - b) =
            (a - (a - b)).factorial * a.descFactorial (a - b) := by
          rw [hab]
        _ = a.factorial := Nat.factorial_mul_descFactorial (Nat.sub_le a b)
    have hratio : (a.factorial : ℝ) / (b.factorial : ℝ) ≤
        (a : ℝ) ^ (a - b) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < b.factorial)]
      exact_mod_cast (calc
        a.factorial = b.factorial * a.descFactorial (a - b) := hfact.symm
        _ ≤ b.factorial * a ^ (a - b) := Nat.mul_le_mul_left _ hdesc
        _ = a ^ (a - b) * b.factorial := Nat.mul_comm _ _)
    calc
      (r : ℝ) ^ b / (b.factorial : ℝ) =
          ((r : ℝ) ^ b * ((a.factorial : ℝ) / (b.factorial : ℝ))) /
            (a.factorial : ℝ) := by field_simp
      _ ≤ ((r : ℝ) ^ b * (a : ℝ) ^ (a - b)) /
            (a.factorial : ℝ) := by gcongr
      _ = ((r : ℝ) ^ a / (a.factorial : ℝ)) *
          ((a : ℝ) / r) ^ (a - b) := by
        rw [div_pow]
        field_simp
        rw [← pow_add, Nat.add_sub_of_le hba]
  calc
    (∑ b ∈ Finset.range (a + 1),
        (r : ℝ) ^ b / (b.factorial : ℝ)) ≤
        ∑ b ∈ Finset.range (a + 1),
          ((r : ℝ) ^ a / (a.factorial : ℝ)) *
            ((a : ℝ) / r) ^ (a - b) :=
      Finset.sum_le_sum hterm
    _ = ((r : ℝ) ^ a / (a.factorial : ℝ)) *
        ∑ b ∈ Finset.range (a + 1), ((a : ℝ) / r) ^ b := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun b => ((a : ℝ) / r) ^ b) (a + 1))
    _ ≤ ((r : ℝ) ^ a / (a.factorial : ℝ)) *
        (1 / (1 - (a : ℝ) / r)) := by
      gcongr
      simpa only [Nat.Ico_zero_eq_range, pow_zero, one_div] using
        (geom_sum_Ico_le_of_lt_one hratio0 hratio1
          (m := 0) (n := a + 1))
    _ = (r : ℝ) ^ (a + 1) /
        ((r - a : ℕ) * a.factorial : ℝ) := by
      rw [Nat.cast_sub ha.le, pow_succ]
      field_simp [hr0.ne']

/-- The paper's coefficientwise one-partition majorant. -/
noncomputable def sharpOnePartitionBound (r p : ℕ) : ℝ :=
  (r.factorial : ℝ) / ((2 : ℝ) ^ p * (p.factorial : ℝ)) *
    (r : ℝ) ^ (r - 2 * p) / ((r - 2 * p).factorial : ℝ)

theorem sharpOnePartitionBound_nonneg (r p : ℕ) :
    0 ≤ sharpOnePartitionBound r p := by
  unfold sharpOnePartitionBound
  positivity

/-- Sharp one-partition estimate, uniformly for partitions of every finite
ground set. -/
theorem restrictedFinpartitionMobiusWeight_le_sharp {V : Type*}
    [Fintype V] [DecidableEq V] (s : Finset V) (p : ℕ) :
    restrictedFinpartitionMobiusWeight s p ≤
      sharpOnePartitionBound s.card p := by
  classical
  induction hr : s.card using Nat.strong_induction_on generalizing s p with
  | h r ih =>
      by_cases hinvalid : r < 2 * p
      · rw [restrictedFinpartitionMobiusWeight_eq_zero_of_lt_two_mul
            (hr ▸ hinvalid)]
        exact sharpOnePartitionBound_nonneg _ _
      · have hpvalid : 2 * p ≤ r := Nat.le_of_not_gt hinvalid
        cases p with
        | zero =>
            by_cases hs0 : s = ∅
            · subst s
              have hr0 : r = 0 := by simpa using hr.symm
              subst r
              simp [sharpOnePartitionBound]
            · rw [restrictedFinpartitionMobiusWeight_zero_of_nonempty
                (Finset.nonempty_iff_ne_empty.mpr hs0)]
              exact sharpOnePartitionBound_nonneg _ _
        | succ p =>
            have hrpos : 0 < r := by omega
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (hr ▸ hrpos)
            let a : ℕ := r - 2 * (p + 1)
            have hadecomp : a + 2 * (p + 1) = r := by
              dsimp [a]
              omega
            have har : a < r := by omega
            have herase : (s.erase v).card = r - 1 := by
              rw [Finset.card_erase_of_mem hv, hr]
            let C : ℝ := ((r - 1).factorial : ℝ) /
              ((2 : ℝ) ^ p * (p.factorial : ℝ))
            let g : ℕ → ℝ := fun k =>
              if 1 ≤ k ∧ k ≤ a + 1 then
                (k.factorial : ℝ) *
                  sharpOnePartitionBound (r - 1 - k) p
              else 0
            have hmajor :
                (∑ A : ↥(s.erase v).powerset,
                    if 1 ≤ A.1.card then
                      (A.1.card.factorial : ℝ) *
                        restrictedFinpartitionMobiusWeight
                          (s \ insert v A.1) p
                    else 0) ≤
                  ∑ k ∈ Finset.range r, ((r - 1).choose k : ℝ) * g k := by
              have hsum := sum_powerset_le_sum_choose (s.erase v)
                (fun A => if 1 ≤ A.card then
                    (A.card.factorial : ℝ) *
                      restrictedFinpartitionMobiusWeight (s \ insert v A) p
                  else 0) g
              rw [herase, Nat.sub_add_cancel hrpos] at hsum
              calc
                (∑ A : ↥(s.erase v).powerset,
                    if 1 ≤ A.1.card then
                      (A.1.card.factorial : ℝ) *
                        restrictedFinpartitionMobiusWeight
                          (s \ insert v A.1) p else 0) =
                    ∑ A ∈ (s.erase v).powerset,
                      if 1 ≤ A.card then
                        (A.card.factorial : ℝ) *
                          restrictedFinpartitionMobiusWeight
                            (s \ insert v A) p else 0 :=
                  Finset.sum_coe_sort (s.erase v).powerset
                    (fun A => if 1 ≤ A.card then
                      (A.card.factorial : ℝ) *
                        restrictedFinpartitionMobiusWeight
                          (s \ insert v A) p else 0)
                _ ≤ _ := by
                  apply hsum
                  intro A hAsub
                  have hvA : v ∉ A := fun h =>
                    (Finset.mem_erase.mp (hAsub h)).1 rfl
                  have hBsub : insert v A ⊆ s := by
                    intro x hx
                    rw [Finset.mem_insert] at hx
                    rcases hx with rfl | hx
                    · exact hv
                    · exact Finset.mem_of_mem_erase (hAsub hx)
                  have hAcard : (insert v A).card = A.card + 1 :=
                    Finset.card_insert_of_notMem hvA
                  have hcompcard : (s \ insert v A).card = r - 1 - A.card := by
                    rw [Finset.card_sdiff_of_subset hBsub, hAcard, hr]
                    omega
                  have hAle : A.card ≤ r - 1 := by
                    rw [← herase]
                    exact Finset.card_le_card hAsub
                  by_cases hApos : 1 ≤ A.card
                  · rw [if_pos hApos]
                    by_cases hAupper : A.card ≤ a + 1
                    · rw [show g A.card =
                          (A.card.factorial : ℝ) *
                            sharpOnePartitionBound (r - 1 - A.card) p by
                          simp [g, hApos, hAupper]]
                      have hlt : (s \ insert v A).card < r := by
                        rw [hcompcard]
                        omega
                      have hIH := ih (s \ insert v A).card hlt
                        (s \ insert v A) p rfl
                      rw [hcompcard] at hIH
                      exact mul_le_mul_of_nonneg_left hIH (by positivity)
                    · have hbad : (s \ insert v A).card < 2 * p := by
                        rw [hcompcard]
                        omega
                      rw [restrictedFinpartitionMobiusWeight_eq_zero_of_lt_two_mul hbad]
                      simp [g, hApos, hAupper]
                  · rw [if_neg hApos]
                    simp [g, hApos]
            have hterm : ∀ k ∈ Finset.range r,
                ((r - 1).choose k : ℝ) * g k ≤
                  if 1 ≤ k ∧ k ≤ a + 1 then
                    C * (r : ℝ) ^ (a + 1 - k) /
                      ((a + 1 - k).factorial : ℝ)
                  else 0 := by
              intro k hk
              by_cases hkvalid : 1 ≤ k ∧ k ≤ a + 1
              · rw [if_pos hkvalid]
                have hkr : k ≤ r - 1 := by omega
                have hrc : r - 1 - k = 2 * p + (a + 1 - k) := by omega
                have hchoose := Nat.choose_mul_factorial_mul_factorial hkr
                rw [show g k = (k.factorial : ℝ) *
                    sharpOnePartitionBound (r - 1 - k) p by
                  simp [g, hkvalid]]
                unfold sharpOnePartitionBound
                rw [show r - 1 - k - 2 * p = a + 1 - k by omega]
                have hpow : ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) ≤
                    (r : ℝ) ^ (a + 1 - k) := by
                  gcongr
                  exact_mod_cast (by omega : r - 1 - k ≤ r)
                have hfac : ((r - 1).choose k : ℝ) *
                    (k.factorial : ℝ) * ((r - 1 - k).factorial : ℝ) =
                    ((r - 1).factorial : ℝ) := by
                  exact_mod_cast hchoose
                dsimp [C]
                calc
                  ((r - 1).choose k : ℝ) *
                      ((k.factorial : ℝ) *
                        (((r - 1 - k).factorial : ℝ) /
                          ((2 : ℝ) ^ p * (p.factorial : ℝ)) *
                          ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) /
                            ((a + 1 - k).factorial : ℝ))) =
                      (((r - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
                        ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) /
                          ((a + 1 - k).factorial : ℝ) := by
                    field_simp
                    calc
                      ((r - 1).choose k : ℝ) * (k.factorial : ℝ) *
                          ((r - 1 - k).factorial : ℝ) *
                            ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) =
                          (((r - 1).choose k : ℝ) * (k.factorial : ℝ) *
                            ((r - 1 - k).factorial : ℝ)) *
                              ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) := by ring
                      _ = ((r - 1).factorial : ℝ) *
                            ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) := by rw [hfac]
                      _ = ((r - 1 - k : ℕ) : ℝ) ^ (a + 1 - k) *
                            ((r - 1).factorial : ℝ) := by ring
                  _ ≤ (((r - 1).factorial : ℝ) /
                        ((2 : ℝ) ^ p * (p.factorial : ℝ))) *
                        (r : ℝ) ^ (a + 1 - k) /
                          ((a + 1 - k).factorial : ℝ) := by gcongr
              · rw [if_neg hkvalid]
                simp [g, hkvalid]
            have hsumterm := Finset.sum_le_sum hterm
            have hsupport :
                (∑ k ∈ Finset.range r,
                    if 1 ≤ k ∧ k ≤ a + 1 then
                      C * (r : ℝ) ^ (a + 1 - k) /
                        ((a + 1 - k).factorial : ℝ)
                    else 0) =
                  C * ∑ b ∈ Finset.range (a + 1),
                    (r : ℝ) ^ b / (b.factorial : ℝ) := by
              have ha2r : a + 2 ≤ r := by omega
              let hfun : ℕ → ℝ := fun k =>
                C * (r : ℝ) ^ (a + 1 - k) /
                  ((a + 1 - k).factorial : ℝ)
              calc
                (∑ k ∈ Finset.range r,
                    if 1 ≤ k ∧ k ≤ a + 1 then
                      C * (r : ℝ) ^ (a + 1 - k) /
                        ((a + 1 - k).factorial : ℝ)
                    else 0) =
                    ∑ k ∈ (Finset.range r).filter
                      (fun k => 1 ≤ k ∧ k ≤ a + 1), hfun k := by
                  rw [Finset.sum_filter]
                _ = ∑ k ∈ Finset.Ico 1 (a + 2), hfun k := by
                  congr 1
                  ext k
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
                  omega
                _ = C * ∑ b ∈ Finset.range (a + 1),
                    (r : ℝ) ^ b / (b.factorial : ℝ) := by
                  dsimp [hfun]
                  simp_rw [mul_div_assoc]
                  rw [← Finset.mul_sum]
                  congr 1
                  have hzero : a + 1 + 1 - (a + 2) = 0 := by omega
                  simpa only [hzero, Nat.add_sub_cancel,
                    Nat.Ico_zero_eq_range] using
                    (Finset.sum_Ico_reflect
                      (fun b => (r : ℝ) ^ b / (b.factorial : ℝ)) 1
                      (m := a + 2) (n := a + 1) (by omega))
            have hpartial := pow_div_factorial_partial_sum_le har
            rw [restrictedFinpartitionMobiusWeight_succ_eq_powerset s v hv p]
            calc
              (∑ A : ↥(s.erase v).powerset,
                  if 1 ≤ A.1.card then
                    (A.1.card.factorial : ℝ) *
                      restrictedFinpartitionMobiusWeight
                        (s \ insert v A.1) p
                  else 0) ≤
                  ∑ k ∈ Finset.range r, ((r - 1).choose k : ℝ) * g k :=
                hmajor
              _ ≤ C * ∑ b ∈ Finset.range (a + 1),
                    (r : ℝ) ^ b / (b.factorial : ℝ) := by
                exact hsumterm.trans_eq hsupport
              _ ≤ C * ((r : ℝ) ^ (a + 1) /
                    ((r - a : ℕ) * a.factorial : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hpartial (by dsimp [C]; positivity)
              _ = sharpOnePartitionBound r (p + 1) := by
                unfold sharpOnePartitionBound
                rw [show r - 2 * (p + 1) = a by omega,
                  show r - a = 2 * (p + 1) by omega,
                  Nat.factorial_succ, pow_succ]
                dsimp [C]
                have hrfact : (((r - 1).factorial : ℕ) : ℝ) * (r : ℝ) =
                    (r.factorial : ℝ) := by
                  exact_mod_cast (by
                    simpa [Nat.mul_comm] using Nat.mul_factorial_pred hrpos.ne')
                field_simp
                rw [← hrfact]
                push_cast
                ring

theorem finpartitionMobiusMagnitude_label_eq {r : ℕ}
    (P : LabelPartition r) :
    finpartitionMobiusMagnitude P = |(partitionMobius P : ℝ)| := by
  rw [abs_partitionMobius_cast]
  unfold finpartitionMobiusMagnitude finpartitionWeight
  exact (Finset.prod_coe_sort P.parts
    (fun B => ((B.card - 1).factorial : ℝ))).symm

theorem restrictedFinpartitionMobiusWeight_univ_eq_onePartition
    (r p : ℕ) :
    restrictedFinpartitionMobiusWeight
        (Finset.univ : Finset (Fin r)) p =
      onePartitionMobiusWeight r p := by
  classical
  rw [restrictedFinpartitionMobiusWeight, onePartitionMobiusWeight]
  simp_rw [finpartitionMobiusMagnitude_label_eq]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by
    intro P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hns, hcard⟩
      exact ⟨fun B => hns B.1 B.2, by simpa using hcard⟩
    · rintro ⟨hns, hcard⟩
      exact ⟨fun B hB => hns ⟨B, hB⟩, by simpa using hcard⟩) _

/-- The sharp one-partition estimate in the paper's original notation. -/
theorem onePartitionMobiusWeight_le_sharp (r p : ℕ) :
    onePartitionMobiusWeight r p ≤ sharpOnePartitionBound r p := by
  rw [← restrictedFinpartitionMobiusWeight_univ_eq_onePartition]
  simpa using restrictedFinpartitionMobiusWeight_le_sharp
    (Finset.univ : Finset (Fin r)) p

/-- A fixed valid pair of block counts has the sharp defect-factorial
majorant. -/
theorem normalized_onePartitionMobiusWeight_mul_le_sharp
    {r p q g : ℕ} (hr : 1 ≤ r)
    (hp : 2 * p ≤ r) (hq : 2 * q ≤ r)
    (hsum : p + q + g = r) :
    onePartitionMobiusWeight r p * onePartitionMobiusWeight r q /
        (r.factorial : ℝ) ≤
      (r : ℝ) ^ (3 * g) /
        ((r - 2 * p).factorial * (r - 2 * q).factorial : ℕ) := by
  let a := r - 2 * p
  let b := r - 2 * q
  have hab : a + b = 2 * g := by dsimp [a, b]; omega
  have hpq : p + q + g = r := hsum
  have hratio : (r.factorial : ℝ) /
      ((2 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ)) ≤
        (r : ℝ) ^ g := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) <
      (2 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ))]
    exact_mod_cast (by
      simpa [mul_assoc] using
        factorial_le_pow_mul_two_pow_mul_factorials hpq)
  have hpbound := onePartitionMobiusWeight_le_sharp r p
  have hqbound := onePartitionMobiusWeight_le_sharp r q
  unfold sharpOnePartitionBound at hpbound hqbound
  change onePartitionMobiusWeight r p * onePartitionMobiusWeight r q /
      (r.factorial : ℝ) ≤
    (r : ℝ) ^ (3 * g) / ((a.factorial * b.factorial : ℕ) : ℝ)
  have hprod := mul_le_mul hpbound hqbound
    (onePartitionMobiusWeight_nonneg r q)
    (sharpOnePartitionBound_nonneg r p)
  calc
    onePartitionMobiusWeight r p * onePartitionMobiusWeight r q /
        (r.factorial : ℝ) ≤
      (((r.factorial : ℝ) / ((2 : ℝ) ^ p * (p.factorial : ℝ)) *
          (r : ℝ) ^ a / (a.factorial : ℝ)) *
        ((r.factorial : ℝ) / ((2 : ℝ) ^ q * (q.factorial : ℝ)) *
          (r : ℝ) ^ b / (b.factorial : ℝ))) /
        (r.factorial : ℝ) := by gcongr
    _ = ((r.factorial : ℝ) /
          ((2 : ℝ) ^ (p + q) * (p.factorial : ℝ) * (q.factorial : ℝ))) *
        (r : ℝ) ^ (2 * g) /
          ((a.factorial * b.factorial : ℕ) : ℝ) := by
      have hrpow : (r : ℝ) ^ a * (r : ℝ) ^ b =
          (r : ℝ) ^ (2 * g) := by rw [← pow_add, hab]
      field_simp
      rw [hrpow, pow_add]
      push_cast
      ring
    _ ≤ (r : ℝ) ^ g * (r : ℝ) ^ (2 * g) /
          ((a.factorial * b.factorial : ℕ) : ℝ) := by gcongr
    _ = (r : ℝ) ^ (3 * g) /
          ((a.factorial * b.factorial : ℕ) : ℝ) := by
      rw [← pow_add]
      congr 2
      omega

private abbrev SharpPairIndex (r g : ℕ) :=
  {pq : Fin (r + 1) × Fin (r + 1) //
    2 * pq.1.1 ≤ r ∧ 2 * pq.2.1 ≤ r ∧ r - pq.1.1 - pq.2.1 = g}

private def sharpPairDefect {r g : ℕ} (x : SharpPairIndex r g) :
    Fin (2 * g + 1) := by
  refine ⟨r - 2 * x.1.1.1, ?_⟩
  omega

private theorem sharpPairDefect_injective {r g : ℕ} :
    Function.Injective (sharpPairDefect : SharpPairIndex r g → Fin (2 * g + 1)) := by
  rintro ⟨⟨xp, xq⟩, hx⟩ ⟨⟨yp, yq⟩, hy⟩ hxy
  have hv := congrArg Fin.val hxy
  dsimp [sharpPairDefect] at hv
  have hxp := hx.1
  have hxq := hx.2.1
  have hxsum := hx.2.2
  have hyp := hy.1
  have hyq := hy.2.1
  have hysum := hy.2.2
  have hv' : r - 2 * xp.1 = r - 2 * yp.1 := hv
  have htwop : 2 * xp.1 = 2 * yp.1 :=
    (tsub_right_inj hxp hyp).mp hv'
  have hpval : xp.1 = yp.1 := by omega
  have hp : xp = yp := Fin.ext hpval
  subst yp
  rw [Nat.sub_sub] at hxsum hysum
  have hxdouble : 2 * xp.1 + 2 * xq.1 ≤ 2 * r :=
    by simpa [two_mul] using Nat.add_le_add hxp hxq
  have hydouble : 2 * xp.1 + 2 * yq.1 ≤ 2 * r :=
    by simpa [two_mul] using Nat.add_le_add hyp hyq
  have hxadd : xp.1 + xq.1 ≤ r := by omega
  have hyadd : xp.1 + yq.1 ≤ r := by omega
  have hadd : xp.1 + xq.1 = xp.1 + yq.1 :=
    (tsub_right_inj hxadd hyadd).mp (hxsum.trans hysum.symm)
  have hqval : xq.1 = yq.1 := by omega
  have hq : xq = yq := Fin.ext hqval
  subst yq
  rfl

private theorem sharpPairDefect_complement {r g : ℕ}
    (x : SharpPairIndex r g) :
    r - 2 * x.1.2.1 = 2 * g - (sharpPairDefect x).1 := by
  dsimp [sharpPairDefect]
  omega

private theorem sum_fin_nat_eq_sum_range {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    (∑ i : Fin n, f i.1) = ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

private noncomputable def sharpPairSummand (r g : ℕ)
    (pq : Fin (r + 1) × Fin (r + 1)) : ℝ :=
  (r : ℝ) ^ (3 * g) /
    ((r - 2 * pq.1.1).factorial *
      (r - 2 * pq.2.1).factorial : ℕ)

private theorem sharpPairIndex_sum_eq (r g : ℕ) :
    (∑ x : SharpPairIndex r g, sharpPairSummand r g x.1) =
      ∑ p ∈ Finset.range (r + 1),
        ∑ q ∈ Finset.range (r + 1),
          if 2 * p ≤ r ∧ 2 * q ≤ r ∧ r - p - q = g then
            (r : ℝ) ^ (3 * g) /
              ((r - 2 * p).factorial * (r - 2 * q).factorial : ℕ)
          else 0 := by
  classical
  rw [← Finset.sum_subtype
    (Finset.univ.filter fun pq : Fin (r + 1) × Fin (r + 1) ↦
      2 * pq.1.1 ≤ r ∧ 2 * pq.2.1 ≤ r ∧ r - pq.1.1 - pq.2.1 = g)
    (by simp) (sharpPairSummand r g)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  unfold sharpPairSummand
  let row : ℕ → ℝ := fun p ↦
    ∑ q : Fin (r + 1),
      if 2 * p ≤ r ∧ 2 * q.1 ≤ r ∧ r - p - q.1 = g then
        (r : ℝ) ^ (3 * g) /
          ((r - 2 * p).factorial * (r - 2 * q.1).factorial : ℕ)
      else 0
  change (∑ p : Fin (r + 1), row p.1) = _
  rw [sum_fin_nat_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p hp
  unfold row
  let col : ℕ → ℝ := fun q ↦
    if 2 * p ≤ r ∧ 2 * q ≤ r ∧ r - p - q = g then
      (r : ℝ) ^ (3 * g) /
        ((r - 2 * p).factorial * (r - 2 * q).factorial : ℕ)
    else 0
  change (∑ q : Fin (r + 1), col q.1) =
    ∑ q ∈ Finset.range (r + 1), col q
  exact sum_fin_nat_eq_sum_range (r + 1) col

private theorem one_div_factorial_mul_factorial_eq_choose_div_factorial
    {n k : ℕ} (hk : k ≤ n) :
    (1 : ℝ) / ((k.factorial * (n - k).factorial : ℕ) : ℝ) =
      (n.choose k : ℝ) / (n.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  exact_mod_cast (by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.symm)

private theorem sharpPairBinomialSum (r g : ℕ) :
    (∑ d : Fin (2 * g + 1),
      (r : ℝ) ^ (3 * g) /
        (d.1.factorial * (2 * g - d.1).factorial : ℕ)) =
      ((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
        ((2 * g).factorial : ℝ) := by
  have hterm (d : Fin (2 * g + 1)) :
      (r : ℝ) ^ (3 * g) /
          (d.1.factorial * (2 * g - d.1).factorial : ℕ) =
        (r : ℝ) ^ (3 * g) *
          ((2 * g).choose d.1 : ℝ) / ((2 * g).factorial : ℝ) := by
    calc
      (r : ℝ) ^ (3 * g) /
          (d.1.factorial * (2 * g - d.1).factorial : ℕ) =
        (r : ℝ) ^ (3 * g) *
          (1 / ((d.1.factorial * (2 * g - d.1).factorial : ℕ) : ℝ)) := by
            ring
      _ = (r : ℝ) ^ (3 * g) *
          ((2 * g).choose d.1 : ℝ) / ((2 * g).factorial : ℝ) := by
        rw [one_div_factorial_mul_factorial_eq_choose_div_factorial
          (Nat.le_of_lt_succ d.2)]
        ring
  simp_rw [hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_fin_eq_sum_range]
  have hs :
      (∑ d ∈ Finset.range (2 * g + 1),
        if h : d < 2 * g + 1 then (((2 * g).choose d : ℕ) : ℝ) else 0) =
      ∑ d ∈ Finset.range (2 * g + 1), (((2 * g).choose d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [dif_pos (Finset.mem_range.mp hd)]
  rw [hs]
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  rw [show (2 : ℝ) ^ (2 * g) = (4 : ℝ) ^ g by
    rw [pow_mul]
    norm_num]
  rw [show (r : ℝ) ^ (3 * g) = ((r : ℝ) ^ 3) ^ g by
    rw [pow_mul]]
  rw [← mul_pow]
  ring

private theorem sharpPairIndex_sum_le (r g : ℕ) :
    (∑ x : SharpPairIndex r g, sharpPairSummand r g x.1) ≤
      ((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
        ((2 * g).factorial : ℝ) := by
  classical
  let f : Fin (2 * g + 1) → ℝ := fun d ↦
    (r : ℝ) ^ (3 * g) /
      (d.1.factorial * (2 * g - d.1).factorial : ℕ)
  calc
    (∑ x : SharpPairIndex r g, sharpPairSummand r g x.1) =
        ∑ x : SharpPairIndex r g, f (sharpPairDefect x) := by
      apply Finset.sum_congr rfl
      intro x hx
      unfold sharpPairSummand f
      rw [sharpPairDefect_complement]
      dsimp [sharpPairDefect]
    _ = ∑ d ∈ (Finset.univ : Finset (SharpPairIndex r g)).image
          sharpPairDefect, f d := by
      rw [Finset.sum_image sharpPairDefect_injective.injOn]
    _ ≤ ∑ d : Fin (2 * g + 1), f d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · simp
      · intro d hd hnot
        unfold f
        positivity
    _ = ((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
        ((2 * g).factorial : ℝ) := by
      unfold f
      exact sharpPairBinomialSum r g

/-- The exact paper partition-pair estimate, valid for every `r,g`. -/
theorem normalized_partitionPairMobiusWeight_le_sharp (r g : ℕ) :
    partitionPairMobiusWeight r g / (r.factorial : ℝ) ≤
      ((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
        ((2 * g).factorial : ℝ) := by
  by_cases hrzero : r = 0
  · subst r
    have hweight : onePartitionMobiusWeight 0 0 = 1 := by
      rw [← restrictedFinpartitionMobiusWeight_univ_eq_onePartition]
      simp
    rw [partitionPairMobiusWeight_eq_grouped]
    cases g <;> simp [hweight]
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrzero
  rw [partitionPairMobiusWeight_eq_grouped, Finset.sum_div]
  calc
    (∑ p ∈ Finset.range (r + 1),
        (∑ q ∈ Finset.range (r + 1),
          if r - p - q = g then
            onePartitionMobiusWeight r p * onePartitionMobiusWeight r q
          else 0) / (r.factorial : ℝ)) ≤
      ∑ p ∈ Finset.range (r + 1),
        ∑ q ∈ Finset.range (r + 1),
          if 2 * p ≤ r ∧ 2 * q ≤ r ∧ r - p - q = g then
            (r : ℝ) ^ (3 * g) /
              ((r - 2 * p).factorial * (r - 2 * q).factorial : ℕ)
          else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro q hq
      by_cases hex : r - p - q = g
      · by_cases hpvalid : 2 * p ≤ r
        · by_cases hqvalid : 2 * q ≤ r
          · rw [if_pos hex, if_pos ⟨hpvalid, hqvalid, hex⟩]
            apply normalized_onePartitionMobiusWeight_mul_le_sharp
              hr hpvalid hqvalid
            omega
          · rw [if_pos hex, if_neg (by simp [hqvalid])]
            have hz := onePartitionMobiusWeight_eq_zero_of_lt_two_mul
              (r := r) (p := q) (by omega)
            rw [hz, mul_zero, zero_div]
        · rw [if_pos hex, if_neg (by simp [hpvalid])]
          have hz := onePartitionMobiusWeight_eq_zero_of_lt_two_mul
            (r := r) (p := p) (by omega)
          rw [hz, zero_mul, zero_div]
      · rw [if_neg hex, if_neg (by simp [hex]), zero_div]
    _ = ∑ x : SharpPairIndex r g, sharpPairSummand r g x.1 :=
      (sharpPairIndex_sum_eq r g).symm
    _ ≤ ((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
        ((2 * g).factorial : ℝ) := by
      exact sharpPairIndex_sum_le r g

end LatinRectangles
