import LatinRectangles.AlternatingOrbit

namespace LatinRectangles

/-! ## Exact enumeration of raw alternating partition pairs -/

theorem labelledAlternatingCycle_isCycle {ell : ℕ}
    (p : LabelledAlternatingCycle ell) : p.1.IsCycle := by
  rw [← Equiv.Perm.card_cycleType_eq_one, p.2]
  simp

theorem labelledAlternatingCycle_support {ell : ℕ}
    (p : LabelledAlternatingCycle ell) : p.1.support = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [← p.1.sum_cycleType, p.2]
  simp

theorem labelledAlternatingCycle_isCycleOn_univ {ell : ℕ}
    (p : LabelledAlternatingCycle ell) :
    p.1.IsCycleOn (Finset.univ : Finset (Fin (2 * ell))) := by
  have hne (x : Fin (2 * ell)) : p.1 x ≠ x := by
    rw [← Equiv.Perm.mem_support, labelledAlternatingCycle_support]
    exact Finset.mem_univ x
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x _hx
    exact Finset.mem_univ (p.1 x)
  · intro x _hx y _hy hxy
    exact p.1.injective hxy
  · intro y _hy
    exact ⟨p.1.symm y, by simp, p.1.apply_symm_apply y⟩
  intro x _hx y _hy
  exact (labelledAlternatingCycle_isCycle p).sameCycle (hne x) (hne y)

def cycleRoot (ell : ℕ) (hell : 0 < ell) : Fin (2 * ell) :=
  ⟨0, by omega⟩

/-- Enumerate the labels by successive powers of a labelled full cycle,
rooted at label zero. -/
noncomputable def labelledCyclePowerEquiv {ell : ℕ} (hell : 0 < ell)
    (p : LabelledAlternatingCycle ell) :
    Fin (2 * ell) ≃ Fin (2 * ell) :=
  Equiv.ofBijective (fun k : Fin (2 * ell) => (p.1 ^ k.val) (cycleRoot ell hell)) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, rfl⟩
    intro i j hij
    apply Fin.ext
    have hmod := ((labelledAlternatingCycle_isCycleOn_univ p).pow_apply_eq_pow_apply
      (Finset.mem_univ (cycleRoot ell hell))).1 hij
    rw [Finset.card_univ, Fintype.card_fin, Nat.ModEq] at hmod
    change i.val % (2 * ell) = j.val % (2 * ell) at hmod
    rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod

@[simp] theorem labelledCyclePowerEquiv_apply {ell : ℕ} (hell : 0 < ell)
    (p : LabelledAlternatingCycle ell) (k : Fin (2 * ell)) :
    labelledCyclePowerEquiv hell p k = (p.1 ^ k.val) (cycleRoot ell hell) := rfl

def cycleSlotNext (ell : ℕ) (qb : Fin ell × Fin 2) : Fin ell × Fin 2 :=
  if qb.2 = 0 then (qb.1, 1) else (finRotate ell qb.1, 0)

@[simp] theorem cycleSlotEquiv_val (ell : ℕ) (qb : Fin ell × Fin 2) :
    (cycleSlotEquiv ell qb).val = qb.2.val + 2 * qb.1.val := rfl

theorem cycleSlotEquiv_next_mod {ell : ℕ} (hell : 0 < ell)
    (qb : Fin ell × Fin 2) :
    ((cycleSlotEquiv ell qb).val + 1) % (2 * ell) =
      (cycleSlotEquiv ell (cycleSlotNext ell qb)).val := by
  obtain ⟨q, b⟩ := qb
  by_cases hb : b = 0
  · subst b
    simp only [cycleSlotNext, if_pos, cycleSlotEquiv_val]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    simp only [cycleSlotNext, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    cases ell with
    | zero => omega
    | succ n =>
        simp only [cycleSlotEquiv_val]
        rw [coe_finRotate]
        by_cases hlast : q = Fin.last n
        · subst q
          rw [if_pos rfl]
          change (1 + 2 * n + 1) % (2 * (n + 1)) = 0
          rw [show 1 + 2 * n + 1 = 2 * (n + 1) by omega, Nat.mod_self]
        · rw [if_neg hlast]
          have hq : q.val ≠ n := by
            intro hval
            apply hlast
            apply Fin.ext
            simpa using hval
          norm_num
          rw [Nat.mod_eq_of_lt (by omega)]
          omega

theorem labelledCyclePowerEquiv_successor_slot {ell : ℕ} (hell : 0 < ell)
    (p : LabelledAlternatingCycle ell) (qb : Fin ell × Fin 2) :
    p.1 (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell qb)) =
      labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (cycleSlotNext ell qb)) := by
  rw [labelledCyclePowerEquiv_apply, labelledCyclePowerEquiv_apply]
  calc
    p.1 ((p.1 ^ (cycleSlotEquiv ell qb).val) (cycleRoot ell hell)) =
        (p.1 ^ ((cycleSlotEquiv ell qb).val + 1)) (cycleRoot ell hell) := by
      rw [pow_succ']
      rfl
    _ = (p.1 ^ (cycleSlotEquiv ell (cycleSlotNext ell qb)).val)
        (cycleRoot ell hell) := by
      apply ((labelledAlternatingCycle_isCycleOn_univ p).pow_apply_eq_pow_apply
        (Finset.mem_univ (cycleRoot ell hell))).2
      rw [Finset.card_univ, Fintype.card_fin, Nat.ModEq]
      rw [Nat.mod_eq_of_lt (cycleSlotEquiv ell (cycleSlotNext ell qb)).isLt]
      exact cycleSlotEquiv_next_mod hell qb

/-- The pair of two-element partitions obtained by pairing consecutive
edges of a rooted labelled cycle, alternately in the row and column
directions. -/
noncomputable def labelledCycleRawPartitions {ell : ℕ} (hell : 0 < ell)
    (p : LabelledAlternatingCycle ell) :
    LabelPartition (2 * ell) × LabelPartition (2 * ell) :=
  let e := (labelledCyclePowerEquiv hell p).symm
  (kernelLabelPartition (canonicalCycleRowCode ell ∘ e),
    kernelLabelPartition (canonicalCycleColumnCode ell ∘ e))

/-- Pulling a kernel partition back by a label equivalence preserves the
cardinality of the corresponding block. -/
theorem card_kernelLabelPartition_comp_equiv_block {r k : ℕ}
    (e : Fin r ≃ Fin r) (f : Fin r → Fin k)
    (B : ↥(kernelLabelPartition (f ∘ e)).parts) :
    B.1.card =
      (partitionBlock (kernelLabelPartition f)
        (e (Classical.choose
          ((kernelLabelPartition (f ∘ e)).nonempty_of_mem_parts B.2)))).1.card := by
  classical
  let x : Fin r := Classical.choose
    ((kernelLabelPartition (f ∘ e)).nonempty_of_mem_parts B.2)
  have hx : x ∈ B.1 := Classical.choose_spec
    ((kernelLabelPartition (f ∘ e)).nonempty_of_mem_parts B.2)
  let C := partitionBlock (kernelLabelPartition f) (e x)
  have hcard : B.1.card = C.1.card := by
    apply Finset.card_bij (fun y _hy => e y)
    · intro y hy
      have hy' : y ∈ (kernelLabelPartition (f ∘ e)).part x := by
        rwa [(kernelLabelPartition (f ∘ e)).part_eq_of_mem B.2 hx]
      change e y ∈ (kernelLabelPartition f).part (e x)
      rw [mem_kernelLabelPartition_part_iff]
      simpa only [Function.comp_apply] using
        (mem_kernelLabelPartition_part_iff (f ∘ e) x y).1 hy'
    · intro y₁ _hy₁ y₂ _hy₂ heq
      exact e.injective heq
    · intro z hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have hz' : z ∈ (kernelLabelPartition f).part (e x) := by
        simpa only [C, partitionBlock] using hz
      have hcode : (f ∘ e) x = (f ∘ e) (e.symm z) := by
        simp only [Function.comp_apply, e.apply_symm_apply]
        exact (mem_kernelLabelPartition_part_iff f (e x) z).1 hz'
      have hmem : e.symm z ∈
          (kernelLabelPartition (f ∘ e)).part x :=
        (mem_kernelLabelPartition_part_iff (f ∘ e) x (e.symm z)).2 hcode
      rwa [(kernelLabelPartition (f ∘ e)).part_eq_of_mem B.2 hx] at hmem
  simpa only [x, C] using hcard

theorem labelledCycleRawPartitions_row_blocks_card_two {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) :
    ∀ B : ↥(labelledCycleRawPartitions hell p).1.parts, B.1.card = 2 := by
  intro B
  let e := (labelledCyclePowerEquiv hell p).symm
  have hcard := card_kernelLabelPartition_comp_equiv_block e
    (canonicalCycleRowCode ell) B
  rw [hcard]
  exact canonicalCycleRowPartition_blocks_card_two ell _

theorem labelledCycleRawPartitions_column_blocks_card_two {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) :
    ∀ B : ↥(labelledCycleRawPartitions hell p).2.parts, B.1.card = 2 := by
  intro B
  let e := (labelledCyclePowerEquiv hell p).symm
  have hcard := card_kernelLabelPartition_comp_equiv_block e
    (canonicalCycleColumnCode ell) B
  rw [hcard]
  exact canonicalCycleColumnPartition_blocks_card_two ell _

theorem partitionBlock_kernelLabelPartition_eq_of_code_eq {r k : ℕ}
    (f : Fin r → Fin k) {x y : Fin r} (hxy : f x = f y) :
    partitionBlock (kernelLabelPartition f) x =
      partitionBlock (kernelLabelPartition f) y := by
  symm
  apply partitionBlock_eq_of_mem
  exact (mem_kernelLabelPartition_part_iff f x y).2 hxy

theorem labelledCycleRawPartitions_row_block_slot {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (q : Fin ell) :
    partitionBlock (labelledCycleRawPartitions hell p).1
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0))) =
      partitionBlock (labelledCycleRawPartitions hell p).1
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 1))) := by
  apply partitionBlock_kernelLabelPartition_eq_of_code_eq
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  simp [canonicalCycleRowCode]

theorem labelledCycleRawPartitions_column_block_slot {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (q : Fin ell) :
    partitionBlock (labelledCycleRawPartitions hell p).2
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 1))) =
      partitionBlock (labelledCycleRawPartitions hell p).2
        (labelledCyclePowerEquiv hell p
          (cycleSlotEquiv ell (finRotate ell q, 0))) := by
  apply partitionBlock_kernelLabelPartition_eq_of_code_eq
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  simp [canonicalCycleColumnCode]

theorem eq_or_eq_pairPartner_of_block_eq {r : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    {x y : Fin r} (hxy : partitionBlock P x = partitionBlock P y) :
    y = x ∨ y = pairPartner P hP x := by
  by_cases h : y = x
  · exact Or.inl h
  · right
    have hy : y ∈ (partitionBlock P x).1.erase x := by
      apply Finset.mem_erase.mpr
      exact ⟨h, by rw [hxy]; exact partitionBlock_mem P y⟩
    rw [erase_partitionBlock_eq_singleton_pairPartner P hP x] at hy
    exact Finset.mem_singleton.mp hy

theorem labelledCycleRawPartitions_row_partner_slot {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (q : Fin ell) :
    pairPartner (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0))) =
      labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 1)) := by
  have hblock := labelledCycleRawPartitions_row_block_slot hell p q
  rcases eq_or_eq_pairPartner_of_block_eq
      (labelledCycleRawPartitions hell p).1
      (labelledCycleRawPartitions_row_blocks_card_two hell p) hblock with h | h
  · exfalso
    apply (labelledCyclePowerEquiv hell p).injective at h
    apply (cycleSlotEquiv ell).injective at h
    have hb : (1 : Fin 2) = 0 := by simpa using congrArg Prod.snd h
    exact (by decide : (1 : Fin 2) ≠ 0) hb
  · exact h.symm

theorem labelledCycleRawPartitions_column_partner_slot {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (q : Fin ell) :
    pairPartner (labelledCycleRawPartitions hell p).2
        (labelledCycleRawPartitions_column_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 1))) =
      labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (finRotate ell q, 0)) := by
  have hblock := labelledCycleRawPartitions_column_block_slot hell p q
  rcases eq_or_eq_pairPartner_of_block_eq
      (labelledCycleRawPartitions hell p).2
      (labelledCycleRawPartitions_column_blocks_card_two hell p) hblock with h | h
  · exfalso
    apply (labelledCyclePowerEquiv hell p).injective at h
    apply (cycleSlotEquiv ell).injective at h
    have hb : (0 : Fin 2) = 1 := by simpa using congrArg Prod.snd h
    exact (by decide : (0 : Fin 2) ≠ 1) hb
  · exact h.symm

theorem finRotate_mk_eq_succ {ell k : ℕ} (hk : k + 1 < ell) :
    finRotate ell (⟨k, by omega⟩ : Fin ell) = ⟨k + 1, hk⟩ := by
  cases ell with
  | zero => omega
  | succ n =>
      apply Fin.ext
      rw [coe_finRotate]
      split_ifs with hlast
      · have hv := congrArg Fin.val hlast
        simp at hv
        omega
      · rfl

theorem labelledCycleRawPartitions_root_reachable_slot_zero_nat {ell k : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (hk : k < ell) :
    PairPartnerReachable (labelledCycleRawPartitions hell p).1
      (labelledCycleRawPartitions hell p).2
      (labelledCycleRawPartitions_row_blocks_card_two hell p)
      (labelledCycleRawPartitions_column_blocks_card_two hell p)
      (labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (⟨0, hell⟩, 0)))
      (labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (⟨k, hk⟩, 0))) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
      have hk0 : k < ell := by omega
      have hreach := ih hk0
      have hrow := (pairPartnerReachable_step
        (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions hell p).2
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCycleRawPartitions_column_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p
          (cycleSlotEquiv ell (⟨k, hk0⟩, 0)))).1
      rw [labelledCycleRawPartitions_row_partner_slot hell p ⟨k, hk0⟩] at hrow
      have hcolumn := (pairPartnerReachable_step
        (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions hell p).2
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCycleRawPartitions_column_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p
          (cycleSlotEquiv ell (⟨k, hk0⟩, 1)))).2
      rw [labelledCycleRawPartitions_column_partner_slot hell p ⟨k, hk0⟩,
        finRotate_mk_eq_succ hk] at hcolumn
      exact hreach.trans (hrow.trans hcolumn)

theorem labelledCycleRawPartitions_root_reachable {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (x : Fin (2 * ell)) :
    PairPartnerReachable (labelledCycleRawPartitions hell p).1
      (labelledCycleRawPartitions hell p).2
      (labelledCycleRawPartitions_row_blocks_card_two hell p)
      (labelledCycleRawPartitions_column_blocks_card_two hell p)
      (labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (⟨0, hell⟩, 0))) x := by
  let qb : Fin ell × Fin 2 :=
    (cycleSlotEquiv ell).symm ((labelledCyclePowerEquiv hell p).symm x)
  have hx : labelledCyclePowerEquiv hell p (cycleSlotEquiv ell qb) = x := by
    simp [qb]
  obtain ⟨q, b⟩ := qb
  have hzero := labelledCycleRawPartitions_root_reachable_slot_zero_nat
    hell p q.isLt
  by_cases hb : b = 0
  · subst b
    simpa only [hx] using hzero
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    have hrow := (pairPartnerReachable_step
      (labelledCycleRawPartitions hell p).1
      (labelledCycleRawPartitions hell p).2
      (labelledCycleRawPartitions_row_blocks_card_two hell p)
      (labelledCycleRawPartitions_column_blocks_card_two hell p)
      (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0)))).1
    rw [labelledCycleRawPartitions_row_partner_slot hell p q] at hrow
    simpa only [hx] using hzero.trans hrow

theorem incidenceRow_reachable_of_pairPartnerReachable {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) {a x : Fin r}
    (hax : PairPartnerReachable ρ σ hρ hσ a x) :
    (partitionIncidenceGraph ρ σ).Reachable
      (Sum.inl (partitionBlock ρ a)) (Sum.inl (partitionBlock ρ x)) := by
  let edge (y : Fin r) :
      (partitionIncidenceGraph ρ σ).Adj
        (Sum.inl (partitionBlock ρ y)) (Sum.inr (partitionBlock σ y)) :=
    ⟨y, partitionBlock_mem ρ y, partitionBlock_mem σ y⟩
  induction hax with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail hxy hstep ih =>
      rcases hstep with rfl | rfl
      · simpa only [partitionBlock_pairPartner ρ hρ] using ih
      · refine ih.trans ((edge _).reachable.trans ?_)
        simpa only [partitionBlock_pairPartner σ hσ] using
          (edge (pairPartner σ hσ _)).symm.reachable

/-- Label transitivity under the two partner involutions is also sufficient
for connectivity of the bipartite incidence graph. -/
theorem partitionPairConnected_of_root_pairPartnerReachable {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (a : Fin r)
    (ha : ∀ x : Fin r, PairPartnerReachable ρ σ hρ hσ a x) :
    PartitionPairConnected ρ σ := by
  change (partitionIncidenceGraph ρ σ).Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl (partitionBlock ρ a), ?_⟩
  intro u
  let x := pairIncidenceRepresentative ρ σ u
  have hrow := incidenceRow_reachable_of_pairPartnerReachable ρ σ hρ hσ (ha x)
  cases u with
  | inl B =>
      have hx := pairIncidenceRepresentative_incident ρ σ (Sum.inl B)
      change partitionBlock ρ x = B at hx
      simpa only [hx] using hrow
  | inr B =>
      have hx := pairIncidenceRepresentative_incident ρ σ (Sum.inr B)
      change partitionBlock σ x = B at hx
      exact hrow.trans (by
        simpa only [hx] using
          (show (partitionIncidenceGraph ρ σ).Adj
              (Sum.inl (partitionBlock ρ x))
              (Sum.inr (partitionBlock σ x)) from
            ⟨x, partitionBlock_mem ρ x, partitionBlock_mem σ x⟩).reachable)

theorem labelledCycleRawPartitions_isAlternatingCyclePair {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) :
    IsAlternatingCyclePair (labelledCycleRawPartitions hell p).1
      (labelledCycleRawPartitions hell p).2 := by
  refine ⟨?_, labelledCycleRawPartitions_row_blocks_card_two hell p,
    labelledCycleRawPartitions_column_blocks_card_two hell p⟩
  exact partitionPairConnected_of_root_pairPartnerReachable
    (labelledCycleRawPartitions hell p).1
    (labelledCycleRawPartitions hell p).2
    (labelledCycleRawPartitions_row_blocks_card_two hell p)
    (labelledCycleRawPartitions_column_blocks_card_two hell p)
    (labelledCyclePowerEquiv hell p
      (cycleSlotEquiv ell (⟨0, hell⟩, 0)))
    (labelledCycleRawPartitions_root_reachable hell p)

theorem alternatingSuccessorPerm_enumeration_zero {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    alternatingSuccessorPerm h a (alternatingPairEnumeration h a (q, 0)) =
      alternatingPairEnumeration h a (q, 1) := by
  have horbit : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (alternatingPairEnumeration h a (q, 0)) :=
    (mem_pairTurnOrbitFinset h a _).1
      ((alternatingPairEnumeration_mem_orbit_iff h a (q, 0)).2 rfl)
  change (if (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (alternatingPairEnumeration h a (q, 0)) then
        rowPartnerPerm ρ σ h.2.1 h.2.2
          (alternatingPairEnumeration h a (q, 0))
      else columnPartnerPerm ρ σ h.2.1 h.2.2
          (alternatingPairEnumeration h a (q, 0))) = _
  rw [if_pos horbit]
  exact rowPartner_enumeration_zero h a q

theorem alternatingSuccessorPerm_enumeration_one {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    alternatingSuccessorPerm h a (alternatingPairEnumeration h a (q, 1)) =
      alternatingPairEnumeration h a (finRotate ell q, 0) := by
  have hnot : ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (alternatingPairEnumeration h a (q, 1)) := by
    intro horbit
    have hmem := (mem_pairTurnOrbitFinset h a _).2 horbit
    have := (alternatingPairEnumeration_mem_orbit_iff h a (q, 1)).1 hmem
    norm_num at this
  change (if (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (alternatingPairEnumeration h a (q, 1)) then
        rowPartnerPerm ρ σ h.2.1 h.2.2
          (alternatingPairEnumeration h a (q, 1))
      else columnPartnerPerm ρ σ h.2.1 h.2.2
          (alternatingPairEnumeration h a (q, 1))) = _
  rw [if_neg hnot]
  exact columnPartner_enumeration_one h a q

theorem partitionBlock_kernelLabelPartition_iff {r k : ℕ}
    (f : Fin r → Fin k) (x y : Fin r) :
    partitionBlock (kernelLabelPartition f) x =
        partitionBlock (kernelLabelPartition f) y ↔
      f x = f y := by
  constructor
  · intro hblock
    have hy : y ∈ (kernelLabelPartition f).part x := by
      change y ∈ (partitionBlock (kernelLabelPartition f) x).1
      rw [hblock]
      exact partitionBlock_mem (kernelLabelPartition f) y
    exact (mem_kernelLabelPartition_part_iff f x y).1 hy
  · exact partitionBlock_kernelLabelPartition_eq_of_code_eq f

theorem labelPartition_eq_of_partitionBlock_iff {r : ℕ}
    (P Q : LabelPartition r)
    (h : ∀ x y : Fin r,
      partitionBlock P x = partitionBlock P y ↔
        partitionBlock Q x = partitionBlock Q y) : P = Q := by
  apply le_antisymm
  · intro B hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    refine ⟨(partitionBlock Q x).1, (partitionBlock Q x).2, ?_⟩
    intro y hy
    have hPyx : partitionBlock P y = partitionBlock P x := by
      rw [partitionBlock_eq_of_mem P y ⟨B, hB⟩ hy,
        partitionBlock_eq_of_mem P x ⟨B, hB⟩ hx]
    have hQyx := (h y x).1 hPyx
    change y ∈ (partitionBlock Q x).1
    rw [← hQyx]
    exact partitionBlock_mem Q y
  · intro B hB
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    refine ⟨(partitionBlock P x).1, (partitionBlock P x).2, ?_⟩
    intro y hy
    have hQyx : partitionBlock Q y = partitionBlock Q x := by
      rw [partitionBlock_eq_of_mem Q y ⟨B, hB⟩ hy,
        partitionBlock_eq_of_mem Q x ⟨B, hB⟩ hx]
    have hPyx := (h y x).2 hQyx
    change y ∈ (partitionBlock P x).1
    rw [← hPyx]
    exact partitionBlock_mem P y

theorem labelledCycleRawPartitions_pairTurn_slot_zero {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (q : Fin ell) :
    pairTurnPerm (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions hell p).2
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCycleRawPartitions_column_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0))) =
      labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (finRotate ell q, 0)) := by
  change pairPartner (labelledCycleRawPartitions hell p).2
      (labelledCycleRawPartitions_column_blocks_card_two hell p)
      (pairPartner (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0)))) = _
  rw [labelledCycleRawPartitions_row_partner_slot,
    labelledCycleRawPartitions_column_partner_slot]

theorem labelledCycleRawPartitions_pairTurn_pow_slot_zero_nat {ell k : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) (hk : k < ell) :
    (pairTurnPerm (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions hell p).2
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCycleRawPartitions_column_blocks_card_two hell p) ^ k)
        (labelledCyclePowerEquiv hell p
          (cycleSlotEquiv ell (⟨0, hell⟩, 0))) =
      labelledCyclePowerEquiv hell p
        (cycleSlotEquiv ell (⟨k, hk⟩, 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk0 : k < ell := by omega
      rw [pow_succ']
      change pairTurnPerm (labelledCycleRawPartitions hell p).1
          (labelledCycleRawPartitions hell p).2
          (labelledCycleRawPartitions_row_blocks_card_two hell p)
          (labelledCycleRawPartitions_column_blocks_card_two hell p)
          ((pairTurnPerm (labelledCycleRawPartitions hell p).1
            (labelledCycleRawPartitions hell p).2
            (labelledCycleRawPartitions_row_blocks_card_two hell p)
            (labelledCycleRawPartitions_column_blocks_card_two hell p) ^ k)
            (labelledCyclePowerEquiv hell p
              (cycleSlotEquiv ell (⟨0, hell⟩, 0)))) = _
      rw [ih hk0, labelledCycleRawPartitions_pairTurn_slot_zero,
        finRotate_mk_eq_succ hk]

theorem labelledCycleRawPartitions_enumeration_eq_power_slot {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell)
    (qb : Fin ell × Fin 2) :
    alternatingPairEnumeration
        (labelledCycleRawPartitions_isAlternatingCyclePair hell p)
        (labelledCyclePowerEquiv hell p
          (cycleSlotEquiv ell (⟨0, hell⟩, 0))) qb =
      labelledCyclePowerEquiv hell p (cycleSlotEquiv ell qb) := by
  obtain ⟨q, b⟩ := qb
  by_cases hb : b = 0
  · subst b
    rw [alternatingPairEnumeration, if_pos rfl]
    exact labelledCycleRawPartitions_pairTurn_pow_slot_zero_nat
      hell p q.isLt
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    rw [alternatingPairEnumeration, if_neg (by decide : (1 : Fin 2) ≠ 0),
      labelledCycleRawPartitions_pairTurn_pow_slot_zero_nat hell p q.isLt]
    change pairPartner (labelledCycleRawPartitions hell p).1
        (labelledCycleRawPartitions_row_blocks_card_two hell p)
        (labelledCyclePowerEquiv hell p (cycleSlotEquiv ell (q, 0))) = _
    exact labelledCycleRawPartitions_row_partner_slot hell p q

theorem labelledCyclePowerEquiv_zero_slot {ell : ℕ} (hell : 0 < ell)
    (p : LabelledAlternatingCycle ell) :
    labelledCyclePowerEquiv hell p
      (cycleSlotEquiv ell (⟨0, hell⟩, 0)) = cycleRoot ell hell := by
  rw [labelledCyclePowerEquiv_apply]
  have hslot : (cycleSlotEquiv ell (⟨0, hell⟩, 0)).val = 0 := rfl
  rw [hslot]
  simp

noncomputable def rawAlternatingCycleToLabelledCycle {ell : ℕ}
    (hell : 0 < ell) (P : RawAlternatingCyclePair ell) :
    LabelledAlternatingCycle ell :=
  ⟨alternatingSuccessorPerm P.2 (cycleRoot ell hell),
    alternatingSuccessorPerm_cycleType P.2 (cycleRoot ell hell)⟩

noncomputable def labelledCycleToRawAlternatingCycle {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) :
    RawAlternatingCyclePair ell :=
  ⟨labelledCycleRawPartitions hell p,
    labelledCycleRawPartitions_isAlternatingCyclePair hell p⟩

theorem rawAlternatingCycleToLabelledCycle_labelledCycleToRaw {ell : ℕ}
    (hell : 0 < ell) (p : LabelledAlternatingCycle ell) :
    rawAlternatingCycleToLabelledCycle hell
        (labelledCycleToRawAlternatingCycle hell p) = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let h := labelledCycleRawPartitions_isAlternatingCyclePair hell p
  obtain ⟨qb, rfl⟩ :=
    (alternatingPairEnumeration_bijective h (cycleRoot ell hell)).2 x
  obtain ⟨q, b⟩ := qb
  have henum (qb : Fin ell × Fin 2) :
      alternatingPairEnumeration h (cycleRoot ell hell) qb =
        labelledCyclePowerEquiv hell p (cycleSlotEquiv ell qb) := by
    simpa only [labelledCyclePowerEquiv_zero_slot hell p] using
      labelledCycleRawPartitions_enumeration_eq_power_slot hell p qb
  by_cases hb : b = 0
  · subst b
    change alternatingSuccessorPerm h (cycleRoot ell hell)
        (alternatingPairEnumeration h (cycleRoot ell hell) (q, 0)) =
      p.1 (alternatingPairEnumeration h (cycleRoot ell hell) (q, 0))
    rw [alternatingSuccessorPerm_enumeration_zero, henum, henum,
      labelledCyclePowerEquiv_successor_slot]
    simp [cycleSlotNext]
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    change alternatingSuccessorPerm h (cycleRoot ell hell)
        (alternatingPairEnumeration h (cycleRoot ell hell) (q, 1)) =
      p.1 (alternatingPairEnumeration h (cycleRoot ell hell) (q, 1))
    rw [alternatingSuccessorPerm_enumeration_one, henum, henum,
      labelledCyclePowerEquiv_successor_slot]
    simp [cycleSlotNext]

theorem alternatingSuccessorPerm_pow_even_nat {ell k : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (hk : k < ell) :
    (alternatingSuccessorPerm h a ^ (2 * k)) a =
      alternatingPairEnumeration h a (⟨k, hk⟩, 0) := by
  induction k with
  | zero => simp [alternatingPairEnumeration]
  | succ k ih =>
      have hk0 : k < ell := by omega
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]
      change alternatingSuccessorPerm h a
          (alternatingSuccessorPerm h a
            ((alternatingSuccessorPerm h a ^ (2 * k)) a)) = _
      rw [ih hk0, alternatingSuccessorPerm_enumeration_zero,
        alternatingSuccessorPerm_enumeration_one, finRotate_mk_eq_succ hk]

theorem alternatingSuccessorPerm_pow_cycleSlot {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (qb : Fin ell × Fin 2) :
    (alternatingSuccessorPerm h a ^ (cycleSlotEquiv ell qb).val) a =
      alternatingPairEnumeration h a qb := by
  obtain ⟨q, b⟩ := qb
  by_cases hb : b = 0
  · subst b
    rw [cycleSlotEquiv_val]
    norm_num
    exact alternatingSuccessorPerm_pow_even_nat h a q.isLt
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    have hval : (cycleSlotEquiv ell (q, 1)).val = 2 * q.val + 1 := by
      rw [cycleSlotEquiv_val]
      norm_num
      omega
    rw [hval, pow_succ']
    change alternatingSuccessorPerm h a
        ((alternatingSuccessorPerm h a ^ (2 * q.val)) a) = _
    rw [alternatingSuccessorPerm_pow_even_nat h a q.isLt,
      alternatingSuccessorPerm_enumeration_zero]

theorem labelledCyclePowerEquiv_rawAlternatingCycle_slot {ell : ℕ}
    (hell : 0 < ell) (P : RawAlternatingCyclePair ell)
    (qb : Fin ell × Fin 2) :
    labelledCyclePowerEquiv hell (rawAlternatingCycleToLabelledCycle hell P)
        (cycleSlotEquiv ell qb) =
      alternatingPairEnumeration P.2 (cycleRoot ell hell) qb := by
  rw [labelledCyclePowerEquiv_apply]
  exact alternatingSuccessorPerm_pow_cycleSlot P.2 (cycleRoot ell hell) qb

theorem labelledCyclePowerEquiv_rawAlternatingCycle_symm {ell : ℕ}
    (hell : 0 < ell) (P : RawAlternatingCyclePair ell) :
    (labelledCyclePowerEquiv hell
        (rawAlternatingCycleToLabelledCycle hell P)).symm =
      alternatingPairLabelEquiv P.2 (cycleRoot ell hell) := by
  apply Equiv.ext
  intro x
  let qb := (alternatingPairEnumerationEquiv P.2 (cycleRoot ell hell)).symm x
  have hx : alternatingPairEnumeration P.2 (cycleRoot ell hell) qb = x :=
    alternatingPairEnumeration_symm_apply P.2 (cycleRoot ell hell) x
  have hp : labelledCyclePowerEquiv hell
      (rawAlternatingCycleToLabelledCycle hell P) (cycleSlotEquiv ell qb) = x := by
    rw [labelledCyclePowerEquiv_rawAlternatingCycle_slot, hx]
  calc
    (labelledCyclePowerEquiv hell
        (rawAlternatingCycleToLabelledCycle hell P)).symm x =
        cycleSlotEquiv ell qb := by
      rw [← hp]
      exact (labelledCyclePowerEquiv hell
        (rawAlternatingCycleToLabelledCycle hell P)).symm_apply_apply _
    _ = alternatingPairLabelEquiv P.2 (cycleRoot ell hell) x := by
      rw [← hx, alternatingPairLabelEquiv_enumeration]

theorem labelledCycleToRawAlternatingCycle_rawAlternatingCycle {ell : ℕ}
    (hell : 0 < ell) (P : RawAlternatingCyclePair ell) :
    labelledCycleToRawAlternatingCycle hell
        (rawAlternatingCycleToLabelledCycle hell P) = P := by
  apply Subtype.ext
  apply Prod.ext
  · apply labelPartition_eq_of_partitionBlock_iff
    intro x y
    let C := cycleIncidencePresentationOfRoot P.2 (cycleRoot ell hell)
    dsimp only [labelledCycleToRawAlternatingCycle]
    change partitionBlock
          (kernelLabelPartition
            (canonicalCycleRowCode ell ∘
              (labelledCyclePowerEquiv hell
                (rawAlternatingCycleToLabelledCycle hell P)).symm)) x =
        partitionBlock
          (kernelLabelPartition
            (canonicalCycleRowCode ell ∘
              (labelledCyclePowerEquiv hell
                (rawAlternatingCycleToLabelledCycle hell P)).symm)) y ↔
      partitionBlock P.1.1 x = partitionBlock P.1.1 y
    rw [iff_comm]
    rw [partitionBlock_kernelLabelPartition_iff,
      labelledCyclePowerEquiv_rawAlternatingCycle_symm hell P]
    constructor
    · intro hxy
      have hc := congrArg C.rowEquiv hxy
      rw [C.row_block, C.row_block] at hc
      exact (partitionBlock_kernelLabelPartition_iff
        (canonicalCycleRowCode ell) _ _).1 hc
    · intro hcode
      apply C.rowEquiv.injective
      rw [C.row_block, C.row_block]
      exact (partitionBlock_kernelLabelPartition_iff
        (canonicalCycleRowCode ell) _ _).2 hcode
  · apply labelPartition_eq_of_partitionBlock_iff
    intro x y
    let C := cycleIncidencePresentationOfRoot P.2 (cycleRoot ell hell)
    dsimp only [labelledCycleToRawAlternatingCycle]
    change partitionBlock
          (kernelLabelPartition
            (canonicalCycleColumnCode ell ∘
              (labelledCyclePowerEquiv hell
                (rawAlternatingCycleToLabelledCycle hell P)).symm)) x =
        partitionBlock
          (kernelLabelPartition
            (canonicalCycleColumnCode ell ∘
              (labelledCyclePowerEquiv hell
                (rawAlternatingCycleToLabelledCycle hell P)).symm)) y ↔
      partitionBlock P.1.2 x = partitionBlock P.1.2 y
    rw [iff_comm]
    rw [partitionBlock_kernelLabelPartition_iff,
      labelledCyclePowerEquiv_rawAlternatingCycle_symm hell P]
    constructor
    · intro hxy
      have hc := congrArg C.columnEquiv hxy
      rw [C.column_block, C.column_block] at hc
      exact (partitionBlock_kernelLabelPartition_iff
        (canonicalCycleColumnCode ell) _ _).1 hc
    · intro hcode
      apply C.columnEquiv.injective
      rw [C.column_block, C.column_block]
      exact (partitionBlock_kernelLabelPartition_iff
        (canonicalCycleColumnCode ell) _ _).2 hcode

noncomputable def rawAlternatingCycleEquivLabelledCycle (ell : ℕ)
    (hell : 0 < ell) : RawAlternatingCyclePair ell ≃ LabelledAlternatingCycle ell where
  toFun := rawAlternatingCycleToLabelledCycle hell
  invFun := labelledCycleToRawAlternatingCycle hell
  left_inv := labelledCycleToRawAlternatingCycle_rawAlternatingCycle hell
  right_inv := rawAlternatingCycleToLabelledCycle_labelledCycleToRaw hell

/-- Exact number of ordered pairs of two-element label partitions whose
incidence multigraph is one alternating cycle. -/
theorem card_rawAlternatingCyclePair (ell : ℕ) (hell : 0 < ell) :
    Fintype.card (RawAlternatingCyclePair ell) = (2 * ell - 1).factorial := by
  rw [Fintype.card_congr (rawAlternatingCycleEquivLabelledCycle ell hell),
    card_labelledAlternatingCycle ell hell]

end LatinRectangles
