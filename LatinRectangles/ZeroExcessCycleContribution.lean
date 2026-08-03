import LatinRectangles.AlternatingCycleCount
import LatinRectangles.ConnectedExcessExpansion
import LatinRectangles.MatrixCycleTensor

/-!
# Exact zero-excess contribution

This file identifies the zero-incidence-excess fibre of the connected
partition expansion with the raw alternating-cycle sector, including its
Möbius sign and exact cardinality.
-/

open scoped BigOperators

namespace LatinRectangles

abbrev NoSingletonAlternatingCyclePair (ell : ℕ) :=
  {p : NoSingletonLabelPartition (2 * ell) ×
      NoSingletonLabelPartition (2 * ell) //
    IsAlternatingCyclePair p.1.1 p.2.1}

/-- Adding the no-singleton proofs to a raw alternating pair is an
equivalence: those proofs already follow from the alternating-cycle
condition. -/
noncomputable def noSingletonAlternatingCyclePairEquivRaw (ell : ℕ) :
    NoSingletonAlternatingCyclePair ell ≃ RawAlternatingCyclePair ell where
  toFun p := ⟨(p.1.1.1, p.1.2.1), p.2⟩
  invFun P :=
    let hns := noSingletonBlocks_of_isAlternatingCyclePair P.2
    ⟨(⟨P.1.1, hns.1⟩, ⟨P.1.2, hns.2⟩), P.2⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  right_inv := by
    intro P
    apply Subtype.ext
    rfl

theorem connected_zero_iff_isAlternatingCyclePair {r : ℕ}
    (P Q : NoSingletonLabelPartition r) :
    (PartitionPairConnected P.1 Q.1 ∧ incidenceExcess P.1 Q.1 = 0) ↔
      IsAlternatingCyclePair P.1 Q.1 := by
  constructor
  · intro h
    exact isAlternatingCyclePair_of_incidenceExcess_eq_zero
      P.1 Q.1 h.1 P.2 Q.2 h.2
  · intro h
    exact ⟨h.1, incidenceExcess_eq_zero_of_isAlternatingCyclePair h⟩

private theorem sum_if_isAlternatingCyclePair_eq_raw_sum {ell : ℕ}
    (f : LabelPartition (2 * ell) → LabelPartition (2 * ell) → ℝ) :
    (∑ P : NoSingletonLabelPartition (2 * ell),
      ∑ Q : NoSingletonLabelPartition (2 * ell),
        if IsAlternatingCyclePair P.1 Q.1 then f P.1 Q.1 else 0) =
      ∑ P : RawAlternatingCyclePair ell, f P.1.1 P.1.2 := by
  classical
  calc
    (∑ P : NoSingletonLabelPartition (2 * ell),
      ∑ Q : NoSingletonLabelPartition (2 * ell),
        if IsAlternatingCyclePair P.1 Q.1 then f P.1 Q.1 else 0) =
        ∑ PQ : NoSingletonLabelPartition (2 * ell) ×
            NoSingletonLabelPartition (2 * ell),
          if IsAlternatingCyclePair PQ.1.1 PQ.2.1 then
            f PQ.1.1 PQ.2.1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ PQ : NoSingletonAlternatingCyclePair ell,
          f PQ.1.1.1 PQ.1.2.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ P : RawAlternatingCyclePair ell, f P.1.1 P.1.2 := by
      apply Fintype.sum_equiv
        (noSingletonAlternatingCyclePairEquivRaw ell)
      intro PQ
      rfl

/-- The complete inner zero-excess sum is the number of raw alternating
cycles times their common canonical Gram-cycle tensor. -/
theorem connectedZeroInnerSum_eq_card_mul_gramCycleTensor {n ell : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (∑ P : NoSingletonLabelPartition (2 * ell),
      ∑ Q : NoSingletonLabelPartition (2 * ell),
        if PartitionPairConnected P.1 Q.1 ∧
            incidenceExcess P.1 Q.1 = 0 then
          (partitionMobius P.1 : ℝ) * (partitionMobius Q.1 : ℝ) *
            partitionContraction E P.1 Q.1
        else 0) =
      (Fintype.card (RawAlternatingCyclePair ell) : ℝ) *
        ∑ b : Fin ell → Fin n,
          ∏ q : Fin ell,
            permanentGram E (b q) (b (finRotate ell q)) := by
  classical
  simp_rw [connected_zero_iff_isAlternatingCyclePair]
  rw [sum_if_isAlternatingCyclePair_eq_raw_sum
    (fun P Q ↦ (partitionMobius P : ℝ) * (partitionMobius Q : ℝ) *
      partitionContraction E P Q)]
  calc
    (∑ P : RawAlternatingCyclePair ell,
        (partitionMobius P.1.1 : ℝ) * (partitionMobius P.1.2 : ℝ) *
          partitionContraction E P.1.1 P.1.2) =
      ∑ _P : RawAlternatingCyclePair ell,
        ∑ b : Fin ell → Fin n,
          ∏ q : Fin ell,
            permanentGram E (b q) (b (finRotate ell q)) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [partitionContraction_eq_gramCycleTensor_of_isAlternatingCyclePair
        E P.2]
      have hm := partitionMobius_mul_eq_one_of_isAlternatingCyclePair P.2
      norm_num [← Int.cast_mul, hm]
    _ = _ := by simp

/-- The exact raw-cycle count has the factorial normalization occurring in
the connected exponential formula. -/
theorem rawAlternatingCyclePair_card_div_factorial (ell : ℕ)
    (hell : 0 < ell) :
    ((Fintype.card (RawAlternatingCyclePair ell) : ℝ) /
        ((2 * ell).factorial : ℝ)) =
      1 / (2 * ell : ℝ) := by
  rw [card_rawAlternatingCyclePair ell hell]
  have hne : (2 * ell : ℝ) ≠ 0 := by positivity
  have hfact : ((2 * ell).factorial : ℝ) =
      (2 * ell : ℝ) * ((2 * ell - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * ell ≠ 0)).symm
  rw [hfact]
  have hpred : (((2 * ell - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    positivity
  field_simp [hne, hpred]

/-- Before identifying the cyclic tensor with a matrix trace, the complete
zero-excess contribution already has precisely the paper's normalized
cycle factor. -/
theorem connectedPartitionSignedContribution_zero_eq_gramCycleTensor
    {n ell : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hell : 0 < ell) :
    connectedPartitionSignedContribution E t (2 * ell) 0 =
      t⁻¹ ^ (2 * ell) *
        (∑ b : Fin ell → Fin n,
          ∏ q : Fin ell,
            permanentGram E (b q) (b (finRotate ell q))) /
          (2 * ell : ℝ) := by
  unfold connectedPartitionSignedContribution
  rw [connectedZeroInnerSum_eq_card_mul_gramCycleTensor]
  calc
    t⁻¹ ^ (2 * ell) / ((2 * ell).factorial : ℝ) *
        ((Fintype.card (RawAlternatingCyclePair ell) : ℝ) *
          ∑ b : Fin ell → Fin n,
            ∏ q : Fin ell,
              permanentGram E (b q) (b (finRotate ell q))) =
      t⁻¹ ^ (2 * ell) *
          ((Fintype.card (RawAlternatingCyclePair ell) : ℝ) /
            ((2 * ell).factorial : ℝ)) *
        ∑ b : Fin ell → Fin n,
          ∏ q : Fin ell,
            permanentGram E (b q) (b (finRotate ell q)) := by ring
    _ = t⁻¹ ^ (2 * ell) *
          (1 / (2 * ell : ℝ)) *
        ∑ b : Fin ell → Fin n,
          ∏ q : Fin ell,
            permanentGram E (b q) (b (finRotate ell q)) := by
      rw [rawAlternatingCyclePair_card_div_factorial ell hell]
    _ = _ := by ring

/-- Scaling the matrix entries by `a` scales a length-`2*ell` cycle
coefficient by `a^(2*ell)`. -/
theorem normalizedCycleCoefficient_smul {n ell : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    normalizedCycleCoefficient (a • E) ell =
      a ^ (2 * ell) * normalizedCycleCoefficient E ell := by
  rw [normalizedCycleCoefficient, normalizedCycleCoefficient, permanentGram,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_pow, Matrix.trace_smul]
  change (a * a) ^ ell * Matrix.trace ((Matrix.transpose E * E) ^ ell) /
      (2 * ell : ℝ) =
    a ^ (2 * ell) *
      (Matrix.trace ((Matrix.transpose E * E) ^ ell) / (2 * ell : ℝ))
  rw [← pow_two, ← pow_mul]
  ring

/-- A zero-excess connected pair has even label degree, so the zero-excess
contribution vanishes in every odd degree. -/
theorem connectedPartitionSignedContribution_zero_of_odd {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hr : Odd r) :
    connectedPartitionSignedContribution E t r 0 = 0 := by
  classical
  unfold connectedPartitionSignedContribution
  suffices hsum :
      (∑ P : NoSingletonLabelPartition r,
        ∑ Q : NoSingletonLabelPartition r,
          if PartitionPairConnected P.1 Q.1 ∧
              incidenceExcess P.1 Q.1 = 0 then
            (partitionMobius P.1 : ℝ) * (partitionMobius Q.1 : ℝ) *
              partitionContraction E P.1 Q.1
          else 0) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro P hP
  apply Finset.sum_eq_zero
  intro Q hQ
  have hnot : ¬ (PartitionPairConnected P.1 Q.1 ∧
      incidenceExcess P.1 Q.1 = 0) := by
    intro hgood
    have hcycle := isAlternatingCyclePair_of_incidenceExcess_eq_zero
      P.1 Q.1 hgood.1 P.2 Q.2 hgood.2
    obtain ⟨ell, hr2, _hPcard, _hQcard⟩ :=
      exists_half_labels_of_isAlternatingCyclePair hcycle
    obtain ⟨k, hk⟩ := hr
    omega
  rw [if_neg hnot]

/-- The zero-excess contribution in degree `2*ell` is exactly the normalized
matrix-cycle coefficient, with the activity scaling absorbed into `E`. -/
theorem connectedPartitionSignedContribution_zero_eq_normalizedCycleCoefficient
    {n ell : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hell : 0 < ell) :
    connectedPartitionSignedContribution E t (2 * ell) 0 =
      normalizedCycleCoefficient ((1 / t) • E) ell := by
  rw [connectedPartitionSignedContribution_zero_eq_gramCycleTensor
      E t hell,
    sum_cycleTensor_eq_trace_pow (permanentGram E) hell]
  rw [normalizedCycleCoefficient_smul]
  unfold normalizedCycleCoefficient
  simp only [one_div]
  ring

/-- Reindexing `ell = m+1`, the even-degree zero-excess contribution is the
corresponding term of the permanent determinant series. -/
theorem connectedPartitionSignedContribution_zero_even_succ_eq_seriesTerm
    {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (m : ℕ) :
    connectedPartitionSignedContribution E t (2 * (m + 1)) 0 =
      permanentCycleSeriesTerm E t m := by
  rw [connectedPartitionSignedContribution_zero_eq_normalizedCycleCoefficient
      E t (by omega),
    normalizedCycleCoefficient_succ_eq_seriesTerm]

/-- Summing over every degree in a finite prefix simply selects its positive
even degrees and reindexes them by half-length. -/
theorem sum_connectedPartitionSignedContribution_zero_eq_cycleSeries
    {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (R : ℕ) :
    (∑ k ∈ Finset.range R,
        connectedPartitionSignedContribution E t (k + 1) 0) =
      ∑ m ∈ Finset.range (R / 2), permanentCycleSeriesTerm E t m := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd' R with ⟨m, hm | hm⟩
      · subst R
        have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
        rw [connectedPartitionSignedContribution_zero_of_odd E t hodd]
        have hdiv0 : (2 * m) / 2 = m := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv0, hdiv, add_zero]
      · subst R
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          connectedPartitionSignedContribution_zero_even_succ_eq_seriesTerm]
        have hdiv0 : (2 * m + 1) / 2 = m := by omega
        have hdiv1 : (2 * (m + 1)) / 2 = m + 1 := by omega
        rw [hdiv0, hdiv1, Finset.sum_range_succ]

end LatinRectangles
