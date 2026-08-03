import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Alternating sums over interval partitions

The combinatorial core of a Penrose partition scheme is independent of
graphs.  A finite family of edge sets is partitioned into Boolean intervals
indexed by a second finite family.  The alternating sum on each interval is
zero or a sign, hence the absolute total is at most the number of indices.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Data exhibiting a finite family `family` as a disjoint union of Boolean
intervals indexed by `bases`. -/
structure FinsetIntervalPartition {E : Type*} [DecidableEq E]
    (family bases : Finset (Finset E)) where
  core : Finset E → Finset E
  closure : Finset E → Finset E
  core_mem : ∀ s ∈ family, core s ∈ bases
  lower_subset_closure : ∀ b ∈ bases, b ⊆ closure b
  fiber_iff : ∀ s b, b ∈ bases →
    ((s ∈ family ∧ core s = b) ↔ b ⊆ s ∧ s ⊆ closure b)

theorem sum_Icc_neg_one_pow_card_le_one {E : Type*} [DecidableEq E]
    {b c : Finset E} (hbc : b ⊆ c) :
    |∑ s ∈ Finset.Icc b c, (-1 : ℤ) ^ s.card| ≤ 1 := by
  classical
  rw [Finset.Icc_eq_image_powerset hbc]
  rw [Finset.sum_image]
  · have hrewrite :
        (∑ u ∈ (c \ b).powerset, (-1 : ℤ) ^ (b ∪ u).card) =
          (-1 : ℤ) ^ b.card *
            ∑ u ∈ (c \ b).powerset, (-1 : ℤ) ^ u.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have hub : u ⊆ c \ b := Finset.mem_powerset.mp hu
      have hdis : Disjoint b u := by
        exact Finset.disjoint_left.mpr fun x hxb hxu ↦
          (Finset.mem_sdiff.mp (hub hxu)).2 hxb
      rw [Finset.card_union_of_disjoint hdis, pow_add]
    rw [hrewrite, Finset.sum_powerset_neg_one_pow_card]
    split_ifs with hzero
    · simp only [mul_one]
      rw [abs_neg_one_pow]
    · simp
  · intro u hu v hv huv
    have hub : u ⊆ c \ b := Finset.mem_powerset.mp hu
    have hvb : v ⊆ c \ b := Finset.mem_powerset.mp hv
    apply Finset.ext
    intro x
    by_cases hxb : x ∈ b
    · have hxu : x ∉ u := fun hxu ↦
        (Finset.mem_sdiff.mp (hub hxu)).2 hxb
      have hxv : x ∉ v := fun hxv ↦
        (Finset.mem_sdiff.mp (hvb hxv)).2 hxb
      simp [hxu, hxv]
    · have hx := Finset.ext_iff.mp huv x
      simpa [hxb] using hx

/-- Regroup a family sum by the Boolean intervals of an interval
partition. -/
theorem FinsetIntervalPartition.sum_eq_sum_Icc {E : Type*} [DecidableEq E]
    {family bases : Finset (Finset E)}
    (P : FinsetIntervalPartition family bases) (f : Finset E → ℤ) :
    ∑ s ∈ family, f s =
      ∑ b ∈ bases, ∑ s ∈ Finset.Icc b (P.closure b), f s := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to P.core_mem f]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr
  · ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact P.fiber_iff s b hb
  · intro s hs
    rfl

/-- Alternating signs on an interval-partitioned family have absolute sum
at most the number of indexing intervals. -/
theorem FinsetIntervalPartition.abs_alternating_sum_le_card
    {E : Type*} [DecidableEq E] {family bases : Finset (Finset E)}
    (P : FinsetIntervalPartition family bases) :
    |∑ s ∈ family, (-1 : ℤ) ^ s.card| ≤ bases.card := by
  rw [P.sum_eq_sum_Icc]
  calc
    |∑ b ∈ bases,
        ∑ s ∈ Finset.Icc b (P.closure b), (-1 : ℤ) ^ s.card| ≤
        ∑ b ∈ bases,
          |∑ s ∈ Finset.Icc b (P.closure b), (-1 : ℤ) ^ s.card| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ bases, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro b hb
      exact sum_Icc_neg_one_pow_card_le_one
        (P.lower_subset_closure b hb)
    _ = bases.card := by simp

end LatinRectangles
