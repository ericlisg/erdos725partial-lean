import LatinRectangles.CycleSector
import LatinRectangles.TreeContraction
import Mathlib.Algebra.Ring.Int.Parity

namespace LatinRectangles

def PairPartnerStep {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x y : Fin r) : Prop :=
  y = pairPartner ρ hρ x ∨ y = pairPartner σ hσ x

def PairPartnerReachable {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x y : Fin r) : Prop :=
  Relation.ReflTransGen (PairPartnerStep ρ σ hρ hσ) x y

theorem pairPartnerReachable_step {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x : Fin r) :
    PairPartnerReachable ρ σ hρ hσ x (pairPartner ρ hρ x) ∧
    PairPartnerReachable ρ σ hρ hσ x (pairPartner σ hσ x) := by
  constructor <;> apply Relation.ReflTransGen.single <;>
    simp [PairPartnerStep]

theorem pairPartnerReachable_of_same_block {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) {x y : Fin r}
    (hxy : partitionBlock ρ x = partitionBlock ρ y ∨
      partitionBlock σ x = partitionBlock σ y) :
    PairPartnerReachable ρ σ hρ hσ x y := by
  rcases hxy with hxy | hxy
  · by_cases h : x = y
    · subst y; exact Relation.ReflTransGen.refl
    · have hy : y ∈ (partitionBlock ρ x).1.erase x := by
        apply Finset.mem_erase.mpr
        exact ⟨Ne.symm h, by rw [hxy]; exact partitionBlock_mem ρ y⟩
      rw [erase_partitionBlock_eq_singleton_pairPartner ρ hρ x] at hy
      have heq : y = pairPartner ρ hρ x := Finset.mem_singleton.mp hy
      subst y
      exact (pairPartnerReachable_step ρ σ hρ hσ x).1
  · by_cases h : x = y
    · subst y; exact Relation.ReflTransGen.refl
    · have hy : y ∈ (partitionBlock σ x).1.erase x := by
        apply Finset.mem_erase.mpr
        exact ⟨Ne.symm h, by rw [hxy]; exact partitionBlock_mem σ y⟩
      rw [erase_partitionBlock_eq_singleton_pairPartner σ hσ x] at hy
      have heq : y = pairPartner σ hσ x := Finset.mem_singleton.mp hy
      subst y
      exact (pairPartnerReachable_step ρ σ hρ hσ x).2

/-- A label is incident to a row or column vertex when that vertex is its
corresponding partition block. -/
def PairLabelIncident {r : ℕ} (ρ σ : LabelPartition r) (x : Fin r) :
    ↥ρ.parts ⊕ ↥σ.parts → Prop
  | Sum.inl B => partitionBlock ρ x = B
  | Sum.inr B => partitionBlock σ x = B

theorem pairPartnerReachable_of_incident_same_vertex {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2)
    {x y : Fin r} {u : ↥ρ.parts ⊕ ↥σ.parts}
    (hx : PairLabelIncident ρ σ x u)
    (hy : PairLabelIncident ρ σ y u) :
    PairPartnerReachable ρ σ hρ hσ x y := by
  cases u with
  | inl B =>
      exact pairPartnerReachable_of_same_block ρ σ hρ hσ
        (Or.inl (hx.trans hy.symm))
  | inr B =>
      exact pairPartnerReachable_of_same_block ρ σ hρ hσ
        (Or.inr (hx.trans hy.symm))

theorem incidenceLabelJoins_pairLabelIncident {r : ℕ}
    (ρ σ : LabelPartition r) {x : Fin r}
    {u v : ↥ρ.parts ⊕ ↥σ.parts}
    (h : IncidenceLabelJoins ρ σ x u v) :
    PairLabelIncident ρ σ x u ∧ PairLabelIncident ρ σ x v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

/-- A canonical label representative of every incidence vertex. -/
noncomputable def pairIncidenceRepresentative {r : ℕ}
    (ρ σ : LabelPartition r) : ↥ρ.parts ⊕ ↥σ.parts → Fin r
  | Sum.inl B => Classical.choose (ρ.nonempty_of_mem_parts B.2)
  | Sum.inr B => Classical.choose (σ.nonempty_of_mem_parts B.2)

theorem pairIncidenceRepresentative_incident {r : ℕ}
    (ρ σ : LabelPartition r) (u : ↥ρ.parts ⊕ ↥σ.parts) :
    PairLabelIncident ρ σ (pairIncidenceRepresentative ρ σ u) u := by
  cases u with
  | inl B =>
      exact partitionBlock_eq_of_mem ρ _ B
        (Classical.choose_spec (ρ.nonempty_of_mem_parts B.2))
  | inr B =>
      exact partitionBlock_eq_of_mem σ _ B
        (Classical.choose_spec (σ.nonempty_of_mem_parts B.2))

theorem incidenceAdj_representatives_pairPartnerReachable {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2)
    {u v : ↥ρ.parts ⊕ ↥σ.parts}
    (huv : (partitionIncidenceGraph ρ σ).Adj u v) :
    PairPartnerReachable ρ σ hρ hσ
      (pairIncidenceRepresentative ρ σ u)
      (pairIncidenceRepresentative ρ σ v) := by
  obtain ⟨x, hx⟩ :=
    (partitionIncidenceGraph_adj_iff_exists_label ρ σ u v).mp huv
  obtain ⟨hxu, hxv⟩ := incidenceLabelJoins_pairLabelIncident ρ σ hx
  exact (pairPartnerReachable_of_incident_same_vertex ρ σ hρ hσ
      (pairIncidenceRepresentative_incident ρ σ u) hxu).trans
    (pairPartnerReachable_of_incident_same_vertex ρ σ hρ hσ hxv
      (pairIncidenceRepresentative_incident ρ σ v))

/-- Every incidence-graph path lifts to a word in the two partner maps
between the chosen label representatives of its endpoints. -/
theorem incidenceReachable_representatives_pairPartnerReachable {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2)
    {u v : ↥ρ.parts ⊕ ↥σ.parts}
    (huv : (partitionIncidenceGraph ρ σ).Reachable u v) :
    PairPartnerReachable ρ σ hρ hσ
      (pairIncidenceRepresentative ρ σ u)
      (pairIncidenceRepresentative ρ σ v) := by
  apply huv.elim
  intro p
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj p ih =>
      exact (incidenceAdj_representatives_pairPartnerReachable ρ σ hρ hσ hadj).trans
        (ih p.reachable)

/-- In a connected pair of two-element partitions, all labels lie in one
orbit under the row- and column-partner involutions. -/
theorem pairPartnerReachable_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    PairPartnerReachable ρ σ h.2.1 h.2.2 a x := by
  let u : ↥ρ.parts ⊕ ↥σ.parts := Sum.inl (partitionBlock ρ a)
  let v : ↥ρ.parts ⊕ ↥σ.parts := Sum.inl (partitionBlock ρ x)
  have huv : (partitionIncidenceGraph ρ σ).Reachable u v :=
    h.1.preconnected u v
  have ha : PairLabelIncident ρ σ a u := by rfl
  have hx : PairLabelIncident ρ σ x v := by rfl
  exact (pairPartnerReachable_of_incident_same_vertex ρ σ h.2.1 h.2.2 ha
      (pairIncidenceRepresentative_incident ρ σ u)).trans
    ((incidenceReachable_representatives_pairPartnerReachable ρ σ h.2.1 h.2.2
      huv).trans
      (pairPartnerReachable_of_incident_same_vertex ρ σ h.2.1 h.2.2
        (pairIncidenceRepresentative_incident ρ σ v) hx))

/-- The two partner involutions, indexed by a Boolean generator. -/
noncomputable def pairPartnerGenerator {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) : Bool → Equiv.Perm (Fin r)
  | false => pairPartnerPerm ρ hρ
  | true => pairPartnerPerm σ hσ

/-- Evaluation of a finite word in the row- and column-partner
permutations, from left to right. -/
noncomputable def pairPartnerWord {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) : List Bool → Fin r → Fin r
  | [], x => x
  | b :: w, x => pairPartnerWord ρ σ hρ hσ w
      (pairPartnerGenerator ρ σ hρ hσ b x)

theorem pairPartnerWord_append {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2)
    (w₁ w₂ : List Bool) (x : Fin r) :
    pairPartnerWord ρ σ hρ hσ (w₁ ++ w₂) x =
      pairPartnerWord ρ σ hρ hσ w₂
        (pairPartnerWord ρ σ hρ hσ w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons b w ih =>
      exact ih (pairPartnerGenerator ρ σ hρ hσ b x)

theorem pairPartnerStep_generator {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (b : Bool) (x : Fin r) :
    PairPartnerStep ρ σ hρ hσ x
      (pairPartnerGenerator ρ σ hρ hσ b x) := by
  cases b <;> simp [pairPartnerGenerator, PairPartnerStep, pairPartnerPerm]

theorem pairPartnerReachable_iff_exists_word {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (a x : Fin r) :
    PairPartnerReachable ρ σ hρ hσ a x ↔
      ∃ w : List Bool, pairPartnerWord ρ σ hρ hσ w a = x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail y z hay hyz ih =>
        obtain ⟨w, hw⟩ := ih
        rcases hyz with hyz | hyz
        · refine ⟨w ++ [false], ?_⟩
          rw [pairPartnerWord_append, hw]
          simpa [pairPartnerWord, pairPartnerGenerator, pairPartnerPerm] using hyz.symm
        · refine ⟨w ++ [true], ?_⟩
          rw [pairPartnerWord_append, hw]
          simpa [pairPartnerWord, pairPartnerGenerator, pairPartnerPerm] using hyz.symm
  · rintro ⟨w, rfl⟩
    induction w generalizing a with
    | nil => exact Relation.ReflTransGen.refl
    | cons b w ih =>
        exact (Relation.ReflTransGen.single
          (pairPartnerStep_generator ρ σ hρ hσ b a)).trans
          (ih (pairPartnerGenerator ρ σ hρ hσ b a))

/-- Explicit finite-word form of transitivity on labels in an alternating
cycle pair. -/
theorem exists_pairPartner_word_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    ∃ w : List Bool, pairPartnerWord ρ σ h.2.1 h.2.2 w a = x :=
  (pairPartnerReachable_iff_exists_word ρ σ h.2.1 h.2.2 a x).mp
    (pairPartnerReachable_of_isAlternatingCyclePair h a x)

noncomputable def rowPartnerPerm {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (_hσ : ∀ B : ↥σ.parts, B.1.card = 2) : Equiv.Perm (Fin r) :=
  pairPartnerPerm ρ hρ

noncomputable def columnPartnerPerm {r : ℕ} (ρ σ : LabelPartition r)
    (_hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) : Equiv.Perm (Fin r) :=
  pairPartnerPerm σ hσ

noncomputable def pairTurnPerm {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) : Equiv.Perm (Fin r) :=
  columnPartnerPerm ρ σ hρ hσ * rowPartnerPerm ρ σ hρ hσ

@[simp] theorem rowPartnerPerm_apply {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x : Fin r) :
    rowPartnerPerm ρ σ hρ hσ x = pairPartner ρ hρ x := rfl

@[simp] theorem columnPartnerPerm_apply {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x : Fin r) :
    columnPartnerPerm ρ σ hρ hσ x = pairPartner σ hσ x := rfl

@[simp] theorem rowPartnerPerm_inv {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) :
    (rowPartnerPerm ρ σ hρ hσ)⁻¹ = rowPartnerPerm ρ σ hρ hσ := rfl

@[simp] theorem columnPartnerPerm_inv {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) :
    (columnPartnerPerm ρ σ hρ hσ)⁻¹ = columnPartnerPerm ρ σ hρ hσ := rfl

@[simp] theorem rowPartnerPerm_mul_self {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) :
    rowPartnerPerm ρ σ hρ hσ * rowPartnerPerm ρ σ hρ hσ = 1 := by
  apply Equiv.ext
  intro x
  exact pairPartner_involutive ρ hρ x

@[simp] theorem columnPartnerPerm_mul_self {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) :
    columnPartnerPerm ρ σ hρ hσ * columnPartnerPerm ρ σ hρ hσ = 1 := by
  apply Equiv.ext
  intro x
  exact pairPartner_involutive σ hσ x

theorem row_mul_turn_zpow {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (z : ℤ) :
    rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ z =
      pairTurnPerm ρ σ hρ hσ ^ (-z) * rowPartnerPerm ρ σ hρ hσ := by
  let R := rowPartnerPerm ρ σ hρ hσ
  let C := columnPartnerPerm ρ σ hρ hσ
  change R * (C * R) ^ z = (C * R) ^ (-z) * R
  rw [zpow_neg, ← inv_zpow, mul_inv_rev]
  change R * (C * R) ^ z = (R * C) ^ z * R
  exact (mul_zpow_mul R C z).symm

theorem column_eq_turn_mul_row {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) :
    columnPartnerPerm ρ σ hρ hσ =
      pairTurnPerm ρ σ hρ hσ * rowPartnerPerm ρ σ hρ hσ := by
  let R := rowPartnerPerm ρ σ hρ hσ
  let C := columnPartnerPerm ρ σ hρ hσ
  change C = (C * R) * R
  rw [mul_assoc]
  have hRR : R * R = 1 := rowPartnerPerm_mul_self ρ σ hρ hσ
  rw [hRR, mul_one]

theorem turn_zpow_mul_row {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (z : ℤ) :
    pairTurnPerm ρ σ hρ hσ ^ z * rowPartnerPerm ρ σ hρ hσ =
      rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ (-z) := by
  simpa using (row_mul_turn_zpow ρ σ hρ hσ (-z)).symm

theorem turn_zpow_mul_column {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (z : ℤ) :
    pairTurnPerm ρ σ hρ hσ ^ z * columnPartnerPerm ρ σ hρ hσ =
      rowPartnerPerm ρ σ hρ hσ *
        pairTurnPerm ρ σ hρ hσ ^ (-(z + 1)) := by
  rw [column_eq_turn_mul_row ρ σ hρ hσ, ← mul_assoc, ← zpow_add_one]
  exact turn_zpow_mul_row ρ σ hρ hσ (z + 1)

theorem row_turn_zpow_mul_row {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (z : ℤ) :
    (rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ z) *
        rowPartnerPerm ρ σ hρ hσ = pairTurnPerm ρ σ hρ hσ ^ (-z) := by
  rw [row_mul_turn_zpow ρ σ hρ hσ z, mul_assoc,
    rowPartnerPerm_mul_self ρ σ hρ hσ, mul_one]

theorem row_turn_zpow_mul_column {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (z : ℤ) :
    (rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ z) *
        columnPartnerPerm ρ σ hρ hσ =
      pairTurnPerm ρ σ hρ hσ ^ (-(z + 1)) := by
  rw [mul_assoc, turn_zpow_mul_column ρ σ hρ hσ z, ← mul_assoc,
    rowPartnerPerm_mul_self ρ σ hρ hσ, one_mul]

noncomputable def pairPartnerWordPerm {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) : List Bool → Equiv.Perm (Fin r)
  | [] => 1
  | b :: w => pairPartnerWordPerm ρ σ hρ hσ w *
      pairPartnerGenerator ρ σ hρ hσ b

theorem pairPartnerWordPerm_apply {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (w : List Bool) (x : Fin r) :
    pairPartnerWordPerm ρ σ hρ hσ w x =
      pairPartnerWord ρ σ hρ hσ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => exact ih (pairPartnerGenerator ρ σ hρ hσ b x)

theorem pairPartnerWordPerm_dihedral_form {r : ℕ}
    (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (w : List Bool) :
    ∃ z : ℤ,
      pairPartnerWordPerm ρ σ hρ hσ w = pairTurnPerm ρ σ hρ hσ ^ z ∨
      pairPartnerWordPerm ρ σ hρ hσ w =
        rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ z := by
  induction w with
  | nil => exact ⟨0, Or.inl (by simp [pairPartnerWordPerm])⟩
  | cons b w ih =>
      obtain ⟨z, hz | hz⟩ := ih
      · cases b
        · refine ⟨-z, Or.inr ?_⟩
          rw [pairPartnerWordPerm, hz]
          exact turn_zpow_mul_row ρ σ hρ hσ z
        · refine ⟨-(z + 1), Or.inr ?_⟩
          rw [pairPartnerWordPerm, hz]
          exact turn_zpow_mul_column ρ σ hρ hσ z
      · cases b
        · refine ⟨-z, Or.inl ?_⟩
          rw [pairPartnerWordPerm, hz]
          exact row_turn_zpow_mul_row ρ σ hρ hσ z
        · refine ⟨-(z + 1), Or.inl ?_⟩
          rw [pairPartnerWordPerm, hz]
          exact row_turn_zpow_mul_column ρ σ hρ hσ z

theorem pairTurn_sameCycle_or_row_sameCycle_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x ∨
      (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle
        (rowPartnerPerm ρ σ h.2.1 h.2.2 a) x := by
  obtain ⟨w, hw⟩ := exists_pairPartner_word_of_isAlternatingCyclePair h a x
  obtain ⟨z, hz | hz⟩ :=
    pairPartnerWordPerm_dihedral_form ρ σ h.2.1 h.2.2 w
  · left
    exact ⟨z, by
      rw [← hw, ← pairPartnerWordPerm_apply ρ σ h.2.1 h.2.2 w a, hz]⟩
  · right
    refine ⟨-z, ?_⟩
    calc
      (pairTurnPerm ρ σ h.2.1 h.2.2 ^ (-z))
          (rowPartnerPerm ρ σ h.2.1 h.2.2 a) =
          (rowPartnerPerm ρ σ h.2.1 h.2.2 *
            pairTurnPerm ρ σ h.2.1 h.2.2 ^ z) a := by
              exact congrArg (fun q : Equiv.Perm (Fin r) => q a)
                (row_mul_turn_zpow ρ σ h.2.1 h.2.2 z).symm
      _ = pairPartnerWordPerm ρ σ h.2.1 h.2.2 w a := by rw [hz]
      _ = pairPartnerWord ρ σ h.2.1 h.2.2 w a :=
        pairPartnerWordPerm_apply ρ σ h.2.1 h.2.2 w a
      _ = x := hw

theorem pairTurn_not_sameCycle_row_of_isAlternatingCyclePair {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) :
    ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (rowPartnerPerm ρ σ h.2.1 h.2.2 a) := by
  rintro ⟨z, hz⟩
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' z
  · let T := pairTurnPerm ρ σ h.2.1 h.2.2
    let R := rowPartnerPerm ρ σ h.2.1 h.2.2
    have hpow : T ^ (-k) * T ^ (2 * k) = T ^ k := by
      rw [← zpow_add]
      congr 1
      ring
    have hfix : R ((T ^ k) a) = (T ^ k) a := by
      calc
        R ((T ^ k) a) = (R * T ^ k) a := rfl
        _ = (T ^ (-k) * R) a := by
          exact congrArg (fun q : Equiv.Perm (Fin r) => q a)
            (row_mul_turn_zpow ρ σ h.2.1 h.2.2 k)
        _ = (T ^ (-k)) (R a) := rfl
        _ = (T ^ (-k)) ((T ^ (2 * k)) a) := by rw [hz]
        _ = (T ^ (-k) * T ^ (2 * k)) a := rfl
        _ = (T ^ k) a := by rw [hpow]
    exact (pairPartner_ne ρ h.2.1 ((T ^ k) a)) (by simpa [R] using hfix)
  · let T := pairTurnPerm ρ σ h.2.1 h.2.2
    let R := rowPartnerPerm ρ σ h.2.1 h.2.2
    let C := columnPartnerPerm ρ σ h.2.1 h.2.2
    have hcform : C * T ^ (k + 1) = T ^ (-k) * R := by
      change columnPartnerPerm ρ σ h.2.1 h.2.2 *
          pairTurnPerm ρ σ h.2.1 h.2.2 ^ (k + 1) =
        pairTurnPerm ρ σ h.2.1 h.2.2 ^ (-k) *
          rowPartnerPerm ρ σ h.2.1 h.2.2
      rw [column_eq_turn_mul_row ρ σ h.2.1 h.2.2, mul_assoc,
        row_mul_turn_zpow ρ σ h.2.1 h.2.2 (k + 1)]
      group
    have hpow : T ^ (-k) * T ^ (2 * k + 1) = T ^ (k + 1) := by
      rw [← zpow_add]
      congr 1
      ring
    have hfix : C ((T ^ (k + 1)) a) = (T ^ (k + 1)) a := by
      calc
        C ((T ^ (k + 1)) a) = (C * T ^ (k + 1)) a := rfl
        _ = (T ^ (-k) * R) a := by rw [hcform]
        _ = (T ^ (-k)) (R a) := rfl
        _ = (T ^ (-k)) ((T ^ (2 * k + 1)) a) := by rw [hz]
        _ = (T ^ (-k) * T ^ (2 * k + 1)) a := rfl
        _ = (T ^ (k + 1)) a := by rw [hpow]
    exact (pairPartner_ne σ h.2.2 ((T ^ (k + 1)) a)) (by simpa [C] using hfix)

@[simp] theorem rowPartnerPerm_apply_self {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x : Fin r) :
    rowPartnerPerm ρ σ hρ hσ (rowPartnerPerm ρ σ hρ hσ x) = x :=
  pairPartner_involutive ρ hρ x

@[simp] theorem columnPartnerPerm_apply_self {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (x : Fin r) :
    columnPartnerPerm ρ σ hρ hσ (columnPartnerPerm ρ σ hρ hσ x) = x :=
  pairPartner_involutive σ hσ x

theorem pairTurn_sameCycle_row {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) {a x : Fin r}
    (hax : (pairTurnPerm ρ σ hρ hσ).SameCycle a x) :
    (pairTurnPerm ρ σ hρ hσ).SameCycle
      (rowPartnerPerm ρ σ hρ hσ a) (rowPartnerPerm ρ σ hρ hσ x) := by
  obtain ⟨z, hz⟩ := hax
  refine ⟨-z, ?_⟩
  calc
    (pairTurnPerm ρ σ hρ hσ ^ (-z)) (rowPartnerPerm ρ σ hρ hσ a) =
        (rowPartnerPerm ρ σ hρ hσ * pairTurnPerm ρ σ hρ hσ ^ z) a := by
          exact congrArg (fun q : Equiv.Perm (Fin r) => q a)
            (row_mul_turn_zpow ρ σ hρ hσ z).symm
    _ = rowPartnerPerm ρ σ hρ hσ
        ((pairTurnPerm ρ σ hρ hσ ^ z) a) := rfl
    _ = rowPartnerPerm ρ σ hρ hσ x := congrArg _ hz

theorem pairTurn_sameCycle_row_iff {r : ℕ} (ρ σ : LabelPartition r)
    (hρ : ∀ B : ↥ρ.parts, B.1.card = 2)
    (hσ : ∀ B : ↥σ.parts, B.1.card = 2) (a x : Fin r) :
    (pairTurnPerm ρ σ hρ hσ).SameCycle
        (rowPartnerPerm ρ σ hρ hσ a) (rowPartnerPerm ρ σ hρ hσ x) ↔
      (pairTurnPerm ρ σ hρ hσ).SameCycle a x := by
  constructor
  · intro h
    have hh := pairTurn_sameCycle_row ρ σ hρ hσ h
    convert hh using 1 <;>
      exact (rowPartnerPerm_apply_self ρ σ hρ hσ _).symm
  · exact pairTurn_sameCycle_row ρ σ hρ hσ

/-- The two turn orbits are exactly complementary. -/
theorem pairTurn_sameCycle_iff_not_row_sameCycle {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x ↔
      ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle
        (rowPartnerPerm ρ σ h.2.1 h.2.2 a) x := by
  constructor
  · intro hax hrax
    exact pairTurn_not_sameCycle_row_of_isAlternatingCyclePair h a
      (hax.trans hrax.symm)
  · intro hn
    rcases pairTurn_sameCycle_or_row_sameCycle_of_isAlternatingCyclePair h a x with
      hax | hrax
    · exact hax
    · exact (hn hrax).elim

theorem pairTurn_sameCycle_row_apply_iff_not {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
        (rowPartnerPerm ρ σ h.2.1 h.2.2 x) ↔
      ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x := by
  have hmap :
      (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
          (rowPartnerPerm ρ σ h.2.1 h.2.2 x) ↔
        (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle
          (rowPartnerPerm ρ σ h.2.1 h.2.2 a) x := by
    constructor
    · intro hx
      have hh := pairTurn_sameCycle_row ρ σ h.2.1 h.2.2 hx
      convert hh using 1
      exact (rowPartnerPerm_apply_self ρ σ h.2.1 h.2.2 x).symm
    · intro hx
      have hh := pairTurn_sameCycle_row ρ σ h.2.1 h.2.2 hx
      convert hh using 1
      exact (rowPartnerPerm_apply_self ρ σ h.2.1 h.2.2 a).symm
  have hcompl := pairTurn_sameCycle_iff_not_row_sameCycle h a x
  tauto

theorem pairTurn_sameCycle_column_apply_iff_not {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
        (columnPartnerPerm ρ σ h.2.1 h.2.2 x) ↔
      ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x := by
  rw [column_eq_turn_mul_row ρ σ h.2.1 h.2.2]
  change (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      (pairTurnPerm ρ σ h.2.1 h.2.2
        (rowPartnerPerm ρ σ h.2.1 h.2.2 x)) ↔ _
  rw [Equiv.Perm.sameCycle_apply_right]
  exact pairTurn_sameCycle_row_apply_iff_not h a x

/-- The rooted alternating successor: use the row partner on the turn orbit
of the root and the column partner on its complementary turn orbit. -/
noncomputable def alternatingSuccessorPerm {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) : Equiv.Perm (Fin r) where
  toFun x := if (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x then
      rowPartnerPerm ρ σ h.2.1 h.2.2 x
    else columnPartnerPerm ρ σ h.2.1 h.2.2 x
  invFun x := if (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x then
      columnPartnerPerm ρ σ h.2.1 h.2.2 x
    else rowPartnerPerm ρ σ h.2.1 h.2.2 x
  left_inv x := by
    by_cases hx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x
    · have hrx : ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
          (rowPartnerPerm ρ σ h.2.1 h.2.2 x) :=
        fun hrx => (pairTurn_sameCycle_row_apply_iff_not h a x).1 hrx hx
      simp only [hx, ↓reduceIte, hrx, rowPartnerPerm_apply_self]
    · have hcx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
          (columnPartnerPerm ρ σ h.2.1 h.2.2 x) :=
        (pairTurn_sameCycle_column_apply_iff_not h a x).2 hx
      simp only [hx, ↓reduceIte, hcx, columnPartnerPerm_apply_self]
  right_inv x := by
    by_cases hx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x
    · have hcx : ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
          (columnPartnerPerm ρ σ h.2.1 h.2.2 x) :=
        fun hcx => (pairTurn_sameCycle_column_apply_iff_not h a x).1 hcx hx
      simp only [hx, ↓reduceIte, hcx, columnPartnerPerm_apply_self]
    · have hrx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
          (rowPartnerPerm ρ σ h.2.1 h.2.2 x) :=
        (pairTurn_sameCycle_row_apply_iff_not h a x).2 hx
      simp only [hx, ↓reduceIte, hrx, rowPartnerPerm_apply_self]

theorem alternatingSuccessorPerm_ne {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) : alternatingSuccessorPerm h a x ≠ x := by
  change (if (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x then
      rowPartnerPerm ρ σ h.2.1 h.2.2 x
    else columnPartnerPerm ρ σ h.2.1 h.2.2 x) ≠ x
  split
  · exact pairPartner_ne ρ h.2.1 x
  · exact pairPartner_ne σ h.2.2 x

theorem alternatingSuccessorPerm_sameCycle_of_step {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) {x y : Fin r}
    (hxy : PairPartnerStep ρ σ h.2.1 h.2.2 x y) :
    (alternatingSuccessorPerm h a).SameCycle x y := by
  rcases hxy with rfl | rfl
  · by_cases hx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x
    · refine ⟨1, ?_⟩
      simp [alternatingSuccessorPerm, hx]
    · refine ⟨-1, ?_⟩
      simp [alternatingSuccessorPerm, hx]
  · by_cases hx : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x
    · refine ⟨-1, ?_⟩
      simp [alternatingSuccessorPerm, hx]
    · refine ⟨1, ?_⟩
      simp [alternatingSuccessorPerm, hx]

theorem alternatingSuccessorPerm_sameCycle {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) : (alternatingSuccessorPerm h a).SameCycle a x := by
  have hreach := pairPartnerReachable_of_isAlternatingCyclePair h a x
  induction hreach with
  | refl => exact Equiv.Perm.SameCycle.rfl
  | tail hxy hstep ih =>
      exact ih.trans (alternatingSuccessorPerm_sameCycle_of_step h a hstep)

theorem alternatingSuccessorPerm_isCycle {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) : (alternatingSuccessorPerm h a).IsCycle := by
  refine ⟨a, alternatingSuccessorPerm_ne h a a, ?_⟩
  intro x hx
  exact alternatingSuccessorPerm_sameCycle h a x

theorem alternatingSuccessorPerm_support {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) : (alternatingSuccessorPerm h a).support = Finset.univ := by
  ext x
  rw [Equiv.Perm.mem_support]
  simp only [Finset.mem_univ, iff_true]
  exact alternatingSuccessorPerm_ne h a x

/-- The rooted successor is one cycle through all `2*ell` labels. -/
theorem alternatingSuccessorPerm_cycleType {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) :
    (alternatingSuccessorPerm h a).cycleType = {2 * ell} := by
  rw [(alternatingSuccessorPerm_isCycle h a).cycleType,
    alternatingSuccessorPerm_support h a]
  simp

/-- The finite orbit of a root under the two-step turn permutation. -/
noncomputable def pairTurnOrbitFinset {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) : Finset (Fin r) :=
  Finset.univ.filter fun x =>
    (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x

@[simp] theorem mem_pairTurnOrbitFinset {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin r) :
    x ∈ pairTurnOrbitFinset h a ↔
      (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x := by
  simp [pairTurnOrbitFinset]

/-- The row involution exchanges the two complementary turn orbits. -/
noncomputable def pairTurnOrbitRowEquiv {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) :
    ↥(pairTurnOrbitFinset h a) ≃ ↥(pairTurnOrbitFinset h a)ᶜ where
  toFun x := ⟨rowPartnerPerm ρ σ h.2.1 h.2.2 x, by
    have hx := (mem_pairTurnOrbitFinset h a x).1 x.2
    rw [Finset.mem_compl, mem_pairTurnOrbitFinset,
      pairTurn_sameCycle_row_apply_iff_not h a x]
    exact Classical.not_not.2 hx⟩
  invFun x := ⟨rowPartnerPerm ρ σ h.2.1 h.2.2 x, by
    have hxmem : (x : Fin r) ∉ pairTurnOrbitFinset h a := by
      simpa only [Finset.mem_compl] using x.2
    have hx : ¬(pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a x :=
      fun hx => hxmem ((mem_pairTurnOrbitFinset h a x).2 hx)
    rw [mem_pairTurnOrbitFinset, pairTurn_sameCycle_row_apply_iff_not h a x]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    exact rowPartnerPerm_apply_self ρ σ h.2.1 h.2.2 x
  right_inv x := by
    apply Subtype.ext
    exact rowPartnerPerm_apply_self ρ σ h.2.1 h.2.2 x

theorem card_pairTurnOrbitFinset {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : (pairTurnOrbitFinset h a).card = ell := by
  have heq : (pairTurnOrbitFinset h a).card =
      ((pairTurnOrbitFinset h a)ᶜ).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (pairTurnOrbitRowEquiv h a)
  rw [Finset.card_compl, Fintype.card_fin] at heq
  have hle := Finset.card_le_univ (pairTurnOrbitFinset h a)
  simp only [Fintype.card_fin] at hle
  omega

theorem pairTurnPerm_isCycleOn_orbit {r : ℕ}
    {ρ σ : LabelPartition r} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin r) :
    (pairTurnPerm ρ σ h.2.1 h.2.2).IsCycleOn
      (pairTurnOrbitFinset h a : Set (Fin r)) := by
  let T := pairTurnPerm ρ σ h.2.1 h.2.2
  refine ⟨?_, ?_⟩
  · refine ⟨?_, T.injective.injOn, ?_⟩
    · intro x hx
      have hx' := (mem_pairTurnOrbitFinset h a x).1 hx
      change T x ∈ pairTurnOrbitFinset h a
      rw [mem_pairTurnOrbitFinset]
      exact (Equiv.Perm.sameCycle_apply_right).2 hx'
    · intro y hy
      refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
      have hy' := (mem_pairTurnOrbitFinset h a y).1 hy
      change T.symm y ∈ pairTurnOrbitFinset h a
      rw [mem_pairTurnOrbitFinset]
      exact (Equiv.Perm.sameCycle_symm_apply_right).2 hy'
  · intro x hx y hy
    exact ((mem_pairTurnOrbitFinset h a x).1 hx).symm.trans
      ((mem_pairTurnOrbitFinset h a y).1 hy)

/-- Rooted coordinates on the two turn orbits.  Bit zero is the turn orbit
of the root; bit one is its image under the row involution. -/
noncomputable def alternatingPairEnumeration {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : Fin ell × Fin 2 → Fin (2 * ell) :=
  fun qb => if qb.2 = 0 then
      (pairTurnPerm ρ σ h.2.1 h.2.2 ^ qb.1.val) a
    else rowPartnerPerm ρ σ h.2.1 h.2.2
      ((pairTurnPerm ρ σ h.2.1 h.2.2 ^ qb.1.val) a)

theorem alternatingPairEnumeration_mem_orbit_iff {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (qb : Fin ell × Fin 2) :
    alternatingPairEnumeration h a qb ∈ pairTurnOrbitFinset h a ↔ qb.2 = 0 := by
  have hq : (pairTurnPerm ρ σ h.2.1 h.2.2).SameCycle a
      ((pairTurnPerm ρ σ h.2.1 h.2.2 ^ qb.1.val) a) := by
    refine ⟨(qb.1.val : ℤ), ?_⟩
    rw [zpow_natCast]
  by_cases hb : qb.2 = 0
  · simp [alternatingPairEnumeration, hb, mem_pairTurnOrbitFinset, hq]
  · rw [alternatingPairEnumeration, if_neg hb, mem_pairTurnOrbitFinset,
      pairTurn_sameCycle_row_apply_iff_not h a]
    simp [hb, hq]

theorem alternatingPairEnumeration_injective {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : Function.Injective (alternatingPairEnumeration h a) := by
  intro qb qb' heq
  have hb0 : qb.2 = 0 ↔ qb'.2 = 0 := by
    rw [← alternatingPairEnumeration_mem_orbit_iff h a qb,
      ← alternatingPairEnumeration_mem_orbit_iff h a qb', heq]
  have hb : qb.2 = qb'.2 := by
    by_cases hz : qb.2 = 0
    · exact hz.trans (hb0.mp hz).symm
    · have hz' : qb'.2 ≠ 0 := fun h => hz (hb0.mpr h)
      exact (Fin.eq_one_of_ne_zero qb.2 hz).trans
        (Fin.eq_one_of_ne_zero qb'.2 hz').symm
  apply Prod.ext
  · apply Fin.ext
    have hpows :
        (pairTurnPerm ρ σ h.2.1 h.2.2 ^ qb.1.val) a =
          (pairTurnPerm ρ σ h.2.1 h.2.2 ^ qb'.1.val) a := by
      by_cases hzero : qb.2 = 0
      · have hzero' : qb'.2 = 0 := hb ▸ hzero
        simpa [alternatingPairEnumeration, hzero, hzero'] using heq
      · apply (rowPartnerPerm ρ σ h.2.1 h.2.2).injective
        have hzero' : qb'.2 ≠ 0 := by simpa only [← hb] using hzero
        simpa [alternatingPairEnumeration, hzero, hzero'] using heq
    have ha : a ∈ pairTurnOrbitFinset h a :=
      (mem_pairTurnOrbitFinset h a a).2 Equiv.Perm.SameCycle.rfl
    have hmod := ((pairTurnPerm_isCycleOn_orbit h a).pow_apply_eq_pow_apply ha).1 hpows
    rw [card_pairTurnOrbitFinset h a] at hmod
    change qb.1.val % ell = qb'.1.val % ell at hmod
    rwa [Nat.mod_eq_of_lt qb.1.isLt, Nat.mod_eq_of_lt qb'.1.isLt] at hmod
  · exact hb

theorem alternatingPairEnumeration_bijective {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : Function.Bijective (alternatingPairEnumeration h a) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨alternatingPairEnumeration_injective h a, ?_⟩
  simp [Nat.mul_comm]

noncomputable def alternatingPairEnumerationEquiv {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : (Fin ell × Fin 2) ≃ Fin (2 * ell) :=
  Equiv.ofBijective (alternatingPairEnumeration h a)
    (alternatingPairEnumeration_bijective h a)

@[simp] theorem alternatingPairEnumerationEquiv_apply {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (qb : Fin ell × Fin 2) :
    alternatingPairEnumerationEquiv h a qb = alternatingPairEnumeration h a qb := rfl

/-- Relabel the rooted alternating pair into canonical slot coordinates. -/
noncomputable def alternatingPairLabelEquiv {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : Fin (2 * ell) ≃ Fin (2 * ell) :=
  (alternatingPairEnumerationEquiv h a).symm.trans (cycleSlotEquiv ell)

@[simp] theorem alternatingPairLabelEquiv_enumeration {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (qb : Fin ell × Fin 2) :
    alternatingPairLabelEquiv h a (alternatingPairEnumeration h a qb) =
      cycleSlotEquiv ell qb := by
  change cycleSlotEquiv ell
      ((alternatingPairEnumerationEquiv h a).symm
        (alternatingPairEnumeration h a qb)) = cycleSlotEquiv ell qb
  exact congrArg (cycleSlotEquiv ell) <| calc
    (alternatingPairEnumerationEquiv h a).symm
        (alternatingPairEnumeration h a qb) =
      (alternatingPairEnumerationEquiv h a).symm
        (alternatingPairEnumerationEquiv h a qb) := by
          rw [alternatingPairEnumerationEquiv_apply]
    _ = qb := (alternatingPairEnumerationEquiv h a).symm_apply_apply qb

theorem alternatingPairEnumeration_symm_apply {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin (2 * ell)) :
    alternatingPairEnumeration h a ((alternatingPairEnumerationEquiv h a).symm x) = x := by
  rw [← alternatingPairEnumerationEquiv_apply]
  exact (alternatingPairEnumerationEquiv h a).apply_symm_apply x

theorem rowPartner_enumeration_zero {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    rowPartnerPerm ρ σ h.2.1 h.2.2
        (alternatingPairEnumeration h a (q, 0)) =
      alternatingPairEnumeration h a (q, 1) := by
  simp [alternatingPairEnumeration]

theorem rowPartner_enumeration_one {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    rowPartnerPerm ρ σ h.2.1 h.2.2
        (alternatingPairEnumeration h a (q, 1)) =
      alternatingPairEnumeration h a (q, 0) := by
  have hone : (1 : Fin 2) ≠ 0 := by decide
  rw [alternatingPairEnumeration, if_neg hone,
    alternatingPairEnumeration, if_pos rfl]
  exact rowPartnerPerm_apply_self ρ σ h.2.1 h.2.2 _

theorem pairTurn_pow_finRotate {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    (pairTurnPerm ρ σ h.2.1 h.2.2 ^ (q.val + 1)) a =
      (pairTurnPerm ρ σ h.2.1 h.2.2 ^ (finRotate ell q).val) a := by
  have ha : a ∈ pairTurnOrbitFinset h a :=
    (mem_pairTurnOrbitFinset h a a).2 Equiv.Perm.SameCycle.rfl
  apply ((pairTurnPerm_isCycleOn_orbit h a).pow_apply_eq_pow_apply ha).2
  rw [card_pairTurnOrbitFinset h a]
  cases ell with
  | zero => exact Fin.elim0 q
  | succ n =>
      change (q.val + 1) % (n + 1) = (finRotate (n + 1) q).val % (n + 1)
      rw [Nat.mod_eq_of_lt (finRotate (n + 1) q).isLt]
      rw [coe_finRotate]
      by_cases hlast : q = Fin.last n
      · simp [hlast]
      · rw [if_neg hlast]
        have hneval : q.val ≠ n := by
          intro hval
          apply hlast
          apply Fin.ext
          simpa using hval
        rw [Nat.mod_eq_of_lt (by omega)]

theorem columnPartner_enumeration_one {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    columnPartnerPerm ρ σ h.2.1 h.2.2
        (alternatingPairEnumeration h a (q, 1)) =
      alternatingPairEnumeration h a (finRotate ell q, 0) := by
  have hone : (1 : Fin 2) ≠ 0 := by decide
  rw [alternatingPairEnumeration, if_neg hone,
    alternatingPairEnumeration, if_pos rfl]
  calc
    columnPartnerPerm ρ σ h.2.1 h.2.2
        (rowPartnerPerm ρ σ h.2.1 h.2.2
          ((pairTurnPerm ρ σ h.2.1 h.2.2 ^ q.val) a)) =
      pairTurnPerm ρ σ h.2.1 h.2.2
        ((pairTurnPerm ρ σ h.2.1 h.2.2 ^ q.val) a) := rfl
    _ = (pairTurnPerm ρ σ h.2.1 h.2.2 ^ (q.val + 1)) a := by
      rw [pow_succ']
      rfl
    _ = _ := pairTurn_pow_finRotate h a q

theorem columnPartner_enumeration_zero {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) (q : Fin ell) :
    columnPartnerPerm ρ σ h.2.1 h.2.2
        (alternatingPairEnumeration h a (q, 0)) =
      alternatingPairEnumeration h a ((finRotate ell).symm q, 1) := by
  have hprev := columnPartner_enumeration_one h a ((finRotate ell).symm q)
  simp only [Equiv.apply_symm_apply] at hprev
  calc
    columnPartnerPerm ρ σ h.2.1 h.2.2
        (alternatingPairEnumeration h a (q, 0)) =
      columnPartnerPerm ρ σ h.2.1 h.2.2
        (columnPartnerPerm ρ σ h.2.1 h.2.2
          (alternatingPairEnumeration h a ((finRotate ell).symm q, 1))) :=
            congrArg (columnPartnerPerm ρ σ h.2.1 h.2.2) hprev.symm
    _ = _ := columnPartnerPerm_apply_self ρ σ h.2.1 h.2.2 _

theorem canonicalCycleRowCode_alternatingPairLabelEquiv_partner {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin (2 * ell)) :
    canonicalCycleRowCode ell
        (alternatingPairLabelEquiv h a
          (rowPartnerPerm ρ σ h.2.1 h.2.2 x)) =
      canonicalCycleRowCode ell (alternatingPairLabelEquiv h a x) := by
  let qb := (alternatingPairEnumerationEquiv h a).symm x
  have hx : alternatingPairEnumeration h a qb = x :=
    alternatingPairEnumeration_symm_apply h a x
  obtain ⟨q, b⟩ := qb
  rw [← hx]
  by_cases hb : b = 0
  · subst b
    rw [rowPartner_enumeration_zero,
      alternatingPairLabelEquiv_enumeration,
      alternatingPairLabelEquiv_enumeration]
    simp [canonicalCycleRowCode]
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    rw [rowPartner_enumeration_one,
      alternatingPairLabelEquiv_enumeration,
      alternatingPairLabelEquiv_enumeration]
    simp [canonicalCycleRowCode]

theorem canonicalCycleColumnCode_alternatingPairLabelEquiv_partner {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a x : Fin (2 * ell)) :
    canonicalCycleColumnCode ell
        (alternatingPairLabelEquiv h a
          (columnPartnerPerm ρ σ h.2.1 h.2.2 x)) =
      canonicalCycleColumnCode ell (alternatingPairLabelEquiv h a x) := by
  let qb := (alternatingPairEnumerationEquiv h a).symm x
  have hx : alternatingPairEnumeration h a qb = x :=
    alternatingPairEnumeration_symm_apply h a x
  obtain ⟨q, b⟩ := qb
  rw [← hx]
  by_cases hb : b = 0
  · subst b
    rw [columnPartner_enumeration_zero,
      alternatingPairLabelEquiv_enumeration,
      alternatingPairLabelEquiv_enumeration]
    simp [canonicalCycleColumnCode]
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    rw [columnPartner_enumeration_one,
      alternatingPairLabelEquiv_enumeration,
      alternatingPairLabelEquiv_enumeration]
    simp [canonicalCycleColumnCode]

theorem eq_or_eq_pairPartner_of_partitionBlock_eq {r : ℕ}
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

noncomputable def pairBlockRepresentative {r : ℕ}
    (P : LabelPartition r) (B : ↥P.parts) : Fin r :=
  Classical.choose (P.nonempty_of_mem_parts B.2)

theorem pairBlockRepresentative_mem {r : ℕ}
    (P : LabelPartition r) (B : ↥P.parts) :
    pairBlockRepresentative P B ∈ B.1 :=
  Classical.choose_spec (P.nonempty_of_mem_parts B.2)

noncomputable def pairBlockCode {r k : ℕ}
    (P : LabelPartition r) (f : Fin r → Fin k) : ↥P.parts → Fin k :=
  fun B => f (pairBlockRepresentative P B)

theorem pairBlockCode_partitionBlock {r k : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    (f : Fin r → Fin k)
    (hinv : ∀ x, f (pairPartner P hP x) = f x) (x : Fin r) :
    pairBlockCode P f (partitionBlock P x) = f x := by
  let y := pairBlockRepresentative P (partitionBlock P x)
  have hyblock : partitionBlock P y = partitionBlock P x :=
    partitionBlock_eq_of_mem P y _ (pairBlockRepresentative_mem P _)
  rcases eq_or_eq_pairPartner_of_partitionBlock_eq P hP hyblock with hxy | hxy
  · simpa [pairBlockCode, y] using congrArg f hxy.symm
  · change f y = f x
    rw [hxy, hinv]

theorem pairBlockCode_surjective {r k : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    (f : Fin r → Fin k) (hf : Function.Surjective f)
    (hinv : ∀ x, f (pairPartner P hP x) = f x) :
    Function.Surjective (pairBlockCode P f) := by
  intro q
  obtain ⟨x, rfl⟩ := hf q
  exact ⟨partitionBlock P x, pairBlockCode_partitionBlock P hP f hinv x⟩

noncomputable def pairBlockCodeEquiv {r k : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    (f : Fin r → Fin k) (hf : Function.Surjective f)
    (hinv : ∀ x, f (pairPartner P hP x) = f x)
    (hcard : Fintype.card ↥P.parts = k) : ↥P.parts ≃ Fin k :=
  Equiv.ofBijective (pairBlockCode P f) <|
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨pairBlockCode_surjective P hP f hf hinv, by simp [hcard]⟩

@[simp] theorem pairBlockCodeEquiv_apply {r k : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2)
    (f : Fin r → Fin k) (hf : Function.Surjective f)
    (hinv : ∀ x, f (pairPartner P hP x) = f x)
    (hcard : Fintype.card ↥P.parts = k) (B : ↥P.parts) :
    pairBlockCodeEquiv P hP f hf hinv hcard B = pairBlockCode P f B := rfl

/-- The canonical incidence presentation obtained from a chosen root label. -/
noncomputable def cycleIncidencePresentationOfRoot {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ)
    (a : Fin (2 * ell)) : CycleIncidencePresentation ρ σ := by
  let eL := alternatingPairLabelEquiv h a
  let fρ : Fin (2 * ell) → Fin ell :=
    fun x => canonicalCycleRowCode ell (eL x)
  let fσ : Fin (2 * ell) → Fin ell :=
    fun x => canonicalCycleColumnCode ell (eL x)
  have hfρ : Function.Surjective fρ := by
    intro q
    obtain ⟨l, hl⟩ := canonicalCycleRowCode_surjective ell q
    refine ⟨eL.symm l, ?_⟩
    simpa [fρ] using hl
  have hfσ : Function.Surjective fσ := by
    intro q
    obtain ⟨l, hl⟩ := canonicalCycleColumnCode_surjective ell q
    refine ⟨eL.symm l, ?_⟩
    simpa [fσ] using hl
  have hinvρ : ∀ x, fρ (pairPartner ρ h.2.1 x) = fρ x := by
    intro x
    exact canonicalCycleRowCode_alternatingPairLabelEquiv_partner h a x
  have hinvσ : ∀ x, fσ (pairPartner σ h.2.2 x) = fσ x := by
    intro x
    exact canonicalCycleColumnCode_alternatingPairLabelEquiv_partner h a x
  have hρsum : (∑ B : ↥ρ.parts, B.1.card) = 2 * ell := by
    calc
      (∑ B : ↥ρ.parts, B.1.card) =
          ∑ B ∈ ρ.parts, B.card :=
        Finset.sum_coe_sort ρ.parts (fun B => B.card)
      _ = 2 * ell := by simpa using ρ.sum_card_parts
  have hσsum : (∑ B : ↥σ.parts, B.1.card) = 2 * ell := by
    calc
      (∑ B : ↥σ.parts, B.1.card) =
          ∑ B ∈ σ.parts, B.card :=
        Finset.sum_coe_sort σ.parts (fun B => B.card)
      _ = 2 * ell := by simpa using σ.sum_card_parts
  have hρtwice : 2 * Fintype.card ↥ρ.parts = 2 * ell := by
    calc
      2 * Fintype.card ↥ρ.parts = ∑ _B : ↥ρ.parts, 2 := by
        simp [mul_comm]
      _ = ∑ B : ↥ρ.parts, B.1.card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (h.2.1 B).symm
      _ = 2 * ell := hρsum
  have hσtwice : 2 * Fintype.card ↥σ.parts = 2 * ell := by
    calc
      2 * Fintype.card ↥σ.parts = ∑ _B : ↥σ.parts, 2 := by
        simp [mul_comm]
      _ = ∑ B : ↥σ.parts, B.1.card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (h.2.2 B).symm
      _ = 2 * ell := hσsum
  have hρcard : Fintype.card ↥ρ.parts = ell := by omega
  have hσcard : Fintype.card ↥σ.parts = ell := by omega
  let eρ0 : ↥ρ.parts ≃ Fin ell :=
    pairBlockCodeEquiv ρ h.2.1 fρ hfρ hinvρ hρcard
  let eσ0 : ↥σ.parts ≃ Fin ell :=
    pairBlockCodeEquiv σ h.2.2 fσ hfσ hinvσ hσcard
  let eρ : ↥ρ.parts ≃ ↥(canonicalCycleRowPartition ell).parts :=
    eρ0.trans (kernelPartsEquiv (canonicalCycleRowCode ell)
      (canonicalCycleRowCode_surjective ell)).symm
  let eσ : ↥σ.parts ≃ ↥(canonicalCycleColumnPartition ell).parts :=
    eσ0.trans (kernelPartsEquiv (canonicalCycleColumnCode ell)
      (canonicalCycleColumnCode_surjective ell)).symm
  refine
    { rowEquiv := eρ
      columnEquiv := eσ
      labelEquiv := eL
      row_block := ?_
      column_block := ?_ }
  · intro l
    apply (kernelPartsEquiv (canonicalCycleRowCode ell)
      (canonicalCycleRowCode_surjective ell)).injective
    simp only [eρ, Equiv.trans_apply, Equiv.apply_symm_apply,
      canonicalCycleRowPartition, kernelPartsEquiv_partitionBlock]
    change pairBlockCode ρ fρ (partitionBlock ρ l) = fρ l
    exact pairBlockCode_partitionBlock ρ h.2.1 fρ hinvρ l
  · intro l
    apply (kernelPartsEquiv (canonicalCycleColumnCode ell)
      (canonicalCycleColumnCode_surjective ell)).injective
    simp only [eσ, Equiv.trans_apply, Equiv.apply_symm_apply,
      canonicalCycleColumnPartition, kernelPartsEquiv_partitionBlock]
    change pairBlockCode σ fσ (partitionBlock σ l) = fσ l
    exact pairBlockCode_partitionBlock σ h.2.2 fσ hinvσ l

theorem exists_cycleIncidencePresentation_of_isAlternatingCyclePair {ell : ℕ}
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ) :
    Nonempty (CycleIncidencePresentation ρ σ) := by
  have hlabels : Nonempty (Fin (2 * ell)) := by
    obtain ⟨u⟩ := h.1.nonempty
    cases u with
    | inl B =>
        exact ⟨Classical.choose (ρ.nonempty_of_mem_parts B.2)⟩
    | inr B =>
        exact ⟨Classical.choose (σ.nonempty_of_mem_parts B.2)⟩
  exact ⟨cycleIncidencePresentationOfRoot h (Classical.choice hlabels)⟩

/-- Every raw alternating pair, without an additional presentation
hypothesis, has the canonical Gram-cycle contraction. -/
theorem partitionContraction_eq_gramCycleTensor_of_isAlternatingCyclePair
    {n ell : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    {ρ σ : LabelPartition (2 * ell)} (h : IsAlternatingCyclePair ρ σ) :
    partitionContraction E ρ σ =
      ∑ b : Fin ell → Fin n,
        ∏ q : Fin ell,
          permanentGram E (b q) (b (finRotate ell q)) := by
  exact (exists_cycleIncidencePresentation_of_isAlternatingCyclePair h).elim
    (partitionContraction_eq_gramCycleTensor_of_presentation E)


end LatinRectangles
