import LatinRectangles.TreeContraction
import LatinRectangles.PartitionEnumeration
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Möbius partition weights and defects

This file develops the arithmetic part of the partition-weight estimate.
For a no-singleton partition the defect `r - 2|P|` is genuine subtraction,
and the two defects of a pair add to twice the incidence excess.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The number of labels beyond two per block. -/
def partitionDefect {r : ℕ} (P : LabelPartition r) : ℕ :=
  r - 2 * Fintype.card ↥P.parts

theorem partitionDefect_add_twice_card_parts {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P) :
    partitionDefect P + 2 * Fintype.card ↥P.parts = r := by
  rw [partitionDefect]
  exact Nat.sub_add_cancel (two_mul_card_parts_le_of_noSingleton P hP)

theorem partitionDefect_eq_sum_block_defects {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P) :
    partitionDefect P = ∑ B : ↥P.parts, (B.1.card - 2) := by
  have hsumcard : (∑ B : ↥P.parts, B.1.card) = r := by
    calc
      (∑ B : ↥P.parts, B.1.card) =
          ∑ B ∈ P.parts, B.card :=
        Finset.sum_coe_sort P.parts (fun B ↦ B.card)
      _ = r := by simpa using P.sum_card_parts
  have hsum : (∑ B : ↥P.parts, (B.1.card - 2)) +
      2 * Fintype.card ↥P.parts = r := by
    calc
      (∑ B : ↥P.parts, (B.1.card - 2)) +
          2 * Fintype.card ↥P.parts =
          ∑ B : ↥P.parts, ((B.1.card - 2) + 2) := by
        rw [Finset.sum_add_distrib]
        simp [mul_comm]
      _ = ∑ B : ↥P.parts, B.1.card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact Nat.sub_add_cancel (hP B)
      _ = r := hsumcard
  have hdef := partitionDefect_add_twice_card_parts P hP
  omega

/-- The sign in the partition-lattice Möbius function has absolute value
one, so only the factorial magnitudes remain. -/
theorem abs_partitionMobius_cast {r : ℕ} (P : LabelPartition r) :
    |(partitionMobius P : ℝ)| =
      ∏ B : ↥P.parts, ((B.1.card - 1).factorial : ℝ) := by
  rw [partitionMobius]
  push_cast
  rw [Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro B hB
  rw [abs_mul, abs_pow]
  norm_num

theorem partitionMobius_cast_abs_nonneg {r : ℕ} (P : LabelPartition r) :
    0 ≤ |(partitionMobius P : ℝ)| := abs_nonneg _

/-- A block factorial may be written as `|B|!/|B|`; this is the local
factor used by the labelled exponential formula. -/
theorem factorial_pred_cast_eq_div {m : ℕ} (hm : 0 < m) :
    ((m - 1).factorial : ℝ) = (m.factorial : ℝ) / m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hk : (↑k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk]
  norm_num

theorem abs_partitionMobius_cast_eq_prod_factorial_div {r : ℕ}
    (P : LabelPartition r) :
    |(partitionMobius P : ℝ)| =
      ∏ B : ↥P.parts, (B.1.card.factorial : ℝ) / B.1.card := by
  rw [abs_partitionMobius_cast]
  apply Finset.prod_congr rfl
  intro B hB
  exact factorial_pred_cast_eq_div
    (P.nonempty_of_mem_parts B.2).card_pos

theorem abs_partitionMobius_cast_eq_one_of_all_blocks_two {r : ℕ}
    (P : LabelPartition r) (hP : ∀ B : ↥P.parts, B.1.card = 2) :
    |(partitionMobius P : ℝ)| = 1 := by
  rw [abs_partitionMobius_cast]
  apply Finset.prod_eq_one
  intro B hB
  rw [hP B]
  norm_num

/-- For a pair in the no-singleton sector, the two one-sided defects add
to twice the incidence excess. -/
theorem partitionDefect_add_partitionDefect {r : ℕ}
    (ρ σ : LabelPartition r) (hρ : NoSingletonBlocks ρ)
    (hσ : NoSingletonBlocks σ) :
    partitionDefect ρ + partitionDefect σ =
      2 * incidenceExcess ρ σ := by
  have hρeq := partitionDefect_add_twice_card_parts ρ hρ
  have hσeq := partitionDefect_add_twice_card_parts σ hσ
  have hblocks := card_parts_add_card_parts_le ρ σ hρ hσ
  rw [incidenceExcess]
  omega

theorem partitionDefect_le_labels {r : ℕ} (P : LabelPartition r) :
    partitionDefect P ≤ r := Nat.sub_le _ _

theorem card_parts_eq_half_sub_defect {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P) :
    2 * Fintype.card ↥P.parts = r - partitionDefect P := by
  have h := partitionDefect_add_twice_card_parts P hP
  omega

/-- Numerical zero-excess classification: both sides are pair partitions
with the same number of blocks, so the number of labels is even. -/
theorem exists_half_card_parts_of_incidenceExcess_eq_zero {r : ℕ}
    (ρ σ : LabelPartition r) (hρ : NoSingletonBlocks ρ)
    (hσ : NoSingletonBlocks σ) (hg : incidenceExcess ρ σ = 0) :
    ∃ ell : ℕ, r = 2 * ell ∧
      Fintype.card ↥ρ.parts = ell ∧ Fintype.card ↥σ.parts = ell := by
  obtain ⟨hρtwo, hσtwo⟩ :=
    all_blocks_card_two_of_incidenceExcess_eq_zero ρ σ hρ hσ hg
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
  have hρcard : r = 2 * Fintype.card ↥ρ.parts := by
    calc
      r = ∑ B : ↥ρ.parts, B.1.card := hρsum.symm
      _ = 2 * Fintype.card ↥ρ.parts := by
        simp_rw [hρtwo]
        simp [mul_comm]
  have hσcard : r = 2 * Fintype.card ↥σ.parts := by
    calc
      r = ∑ B : ↥σ.parts, B.1.card := hσsum.symm
      _ = 2 * Fintype.card ↥σ.parts := by
        simp_rw [hσtwo]
        simp [mul_comm]
  refine ⟨Fintype.card ↥ρ.parts, hρcard, rfl, ?_⟩
  omega

/-! ## A factorially normalised aggregate bound -/

/-- After removing the initial factor `1`, the remaining factors in
`(t+1)!` are all at most `r`. -/
theorem factorial_succ_le_pow_of_add_two_le (t r : ℕ) (htr : t + 2 ≤ r) :
    (t + 1).factorial ≤ r ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        (t + 1 + 1).factorial =
            (t + 1).factorial * (t + 2) := by
          rw [Nat.factorial_succ]
          ring
        _ ≤ r ^ t * r :=
          Nat.mul_le_mul (ih (by omega)) (by omega)
        _ = r ^ (t + 1) := (pow_succ r t).symm

/-- The Möbius magnitude of a no-singleton partition is controlled by one
power of `r` for each label beyond the first two in its block. -/
theorem abs_partitionMobius_cast_le_pow_defect {r : ℕ}
    (P : LabelPartition r) (hP : NoSingletonBlocks P) :
    |(partitionMobius P : ℝ)| ≤ (r : ℝ) ^ partitionDefect P := by
  rw [abs_partitionMobius_cast,
    partitionDefect_eq_sum_block_defects P hP]
  calc
    (∏ B : ↥P.parts, (((B.1.card - 1).factorial : ℕ) : ℝ)) ≤
        ∏ B : ↥P.parts, (r : ℝ) ^ (B.1.card - 2) := by
      apply Finset.prod_le_prod
      · intro B hB
        positivity
      · intro B hB
        have hlocal := factorial_succ_le_pow_of_add_two_le
          (B.1.card - 2) r (by
            have htwo := hP B
            have hcard : B.1.card ≤ r := by
              simpa using B.1.card_le_univ
            omega)
        have heq : B.1.card - 2 + 1 = B.1.card - 1 := by
          have htwo := hP B
          omega
        rw [← heq]
        exact_mod_cast hlocal
    _ = (r : ℝ) ^ ∑ B : ↥P.parts, (B.1.card - 2) := by
      exact Finset.prod_pow_eq_pow_sum _ _ _

/-- Total absolute Möbius weight of no-singleton partitions with exactly
`p` blocks. -/
noncomputable def onePartitionMobiusWeight (r p : ℕ) : ℝ :=
  ∑ P : {P : LabelPartition r //
      NoSingletonBlocks P ∧ Fintype.card ↥P.parts = p},
    |(partitionMobius P.1 : ℝ)|

theorem onePartitionMobiusWeight_nonneg (r p : ℕ) :
    0 ≤ onePartitionMobiusWeight r p := by
  exact Finset.sum_nonneg fun P hP ↦ abs_nonneg _

/-- Direct ordered-block counting gives the one-partition estimate needed
below.  It is weaker than the paper's coefficientwise generating-function
bound only by an exponential factor, which remains summable in the
small-line-norm regime. -/
theorem onePartitionMobiusWeight_le {r p : ℕ} :
    onePartitionMobiusWeight r p ≤
      (r : ℝ) ^ (r - 2 * p) * (p : ℝ) ^ r /
        (p.factorial : ℝ) := by
  classical
  let A := {P : LabelPartition r //
    NoSingletonBlocks P ∧ Fintype.card ↥P.parts = p}
  let B := {P : LabelPartition r // Fintype.card ↥P.parts = p}
  have hterm : ∀ P : A,
      |(partitionMobius P.1 : ℝ)| ≤ (r : ℝ) ^ (r - 2 * p) := by
    intro P
    have hdef : partitionDefect P.1 = r - 2 * p := by
      rw [partitionDefect]
      simp only [P.2.2]
    simpa only [hdef] using
      abs_partitionMobius_cast_le_pow_defect P.1 P.2.1
  have hcardAB : Fintype.card A ≤ Fintype.card B := by
    let f : A → B := fun P ↦ ⟨P.1, P.2.2⟩
    exact Fintype.card_le_of_injective f (by
      intro P Q hPQ
      apply Subtype.ext
      simpa only [f] using congrArg Subtype.val hPQ)
  have hcountNat : p.factorial * Fintype.card B ≤ p ^ r :=
    factorial_mul_card_partitions_with_card_le r p
  have hcount : (Fintype.card B : ℝ) ≤
      (p : ℝ) ^ r / (p.factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < p.factorial)]
    exact_mod_cast (by simpa [mul_comm] using hcountNat)
  calc
    onePartitionMobiusWeight r p ≤
        ∑ _P : A, (r : ℝ) ^ (r - 2 * p) := by
      apply Finset.sum_le_sum
      intro P hP
      exact hterm P
    _ = (Fintype.card A : ℝ) * (r : ℝ) ^ (r - 2 * p) := by
      simp [mul_comm]
    _ ≤ (Fintype.card B : ℝ) * (r : ℝ) ^ (r - 2 * p) := by
      gcongr
    _ ≤ ((p : ℝ) ^ r / (p.factorial : ℝ)) *
        (r : ℝ) ^ (r - 2 * p) := by
      gcongr
    _ = (r : ℝ) ^ (r - 2 * p) * (p : ℝ) ^ r /
        (p.factorial : ℝ) := by ring

end LatinRectangles
