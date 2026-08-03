import LatinRectangles.PartitionWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Möbius weights for pairs of partitions

This file groups the two partition sums by their numbers of blocks.  The
grouping is finite and exact; no generating-function identity is used.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Partitions in the sector where singleton cancellation has already been
performed. -/
abbrev NoSingletonLabelPartition (r : ℕ) :=
  {P : LabelPartition r // NoSingletonBlocks P}

def noSingletonPartitionBlockCount {r : ℕ}
    (P : NoSingletonLabelPartition r) : ℕ :=
  Fintype.card ↥P.1.parts

/-- A finite sum can be split exactly according to a bounded natural-valued
grade. -/
theorem sum_eq_sum_range_grade {X : Type*} [Fintype X] (r : ℕ)
    (grade : X → ℕ) (hgrade : ∀ x, grade x ≤ r) (f : X → ℝ) :
    (∑ x : X, f x) =
      ∑ p ∈ Finset.range (r + 1),
        ∑ x : X, if grade x = p then f x else 0 := by
  classical
  symm
  calc
    (∑ p ∈ Finset.range (r + 1),
        ∑ x : X, if grade x = p then f x else 0) =
        ∑ x : X, ∑ p ∈ Finset.range (r + 1),
          if grade x = p then f x else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ x : X, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_eq_single (grade x)]
      · simp
      · intro b hb hne
        simp [hne.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hgrade x))))

theorem card_parts_le_labels {r : ℕ} (P : LabelPartition r) :
    Fintype.card ↥P.parts ≤ r := by
  calc
    Fintype.card ↥P.parts = P.parts.card :=
      (card_parts_eq_fintype_card P).symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := P.card_parts_le_card
    _ = r := by simp

/-- The subtype sum used in `onePartitionMobiusWeight` may equivalently be
written as a grade-restricted sum over all no-singleton partitions. -/
theorem onePartitionMobiusWeight_eq_grade_sum (r p : ℕ) :
    onePartitionMobiusWeight r p =
      ∑ P : NoSingletonLabelPartition r,
        if Fintype.card ↥P.1.parts = p then
          |(partitionMobius P.1 : ℝ)| else 0 := by
  classical
  rw [onePartitionMobiusWeight]
  let e : {P : LabelPartition r //
      NoSingletonBlocks P ∧ Fintype.card ↥P.parts = p} ≃
      {P : NoSingletonLabelPartition r //
        noSingletonPartitionBlockCount P = p} := {
    toFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, P.2.2⟩
    invFun := fun P ↦ ⟨P.1.1, P.1.2, P.2⟩
    left_inv := by intro P; rfl
    right_inv := by intro P; rfl }
  calc
    (∑ P : {P : LabelPartition r //
        NoSingletonBlocks P ∧ Fintype.card ↥P.parts = p},
        |(partitionMobius P.1 : ℝ)|) =
        ∑ P : {P : NoSingletonLabelPartition r //
          noSingletonPartitionBlockCount P = p},
          |(partitionMobius P.1.1 : ℝ)| := by
      apply Fintype.sum_equiv e
      intro P
      rfl
    _ = ∑ P : NoSingletonLabelPartition r,
        if Fintype.card ↥P.1.parts = p then
          |(partitionMobius P.1 : ℝ)| else 0 := by
      let s := (Finset.univ : Finset (NoSingletonLabelPartition r)).filter
        (fun P ↦ noSingletonPartitionBlockCount P = p)
      calc
        (∑ P : {P : NoSingletonLabelPartition r //
            noSingletonPartitionBlockCount P = p},
            |(partitionMobius P.1.1 : ℝ)|) =
            ∑ P ∈ s, |(partitionMobius P.1 : ℝ)| := by
          exact (Finset.sum_subtype s (by simp [s])
            (fun P ↦ |(partitionMobius P.1 : ℝ)|)).symm
        _ = ∑ P : NoSingletonLabelPartition r,
            if Fintype.card ↥P.1.parts = p then
              |(partitionMobius P.1 : ℝ)| else 0 := by
          simp only [s, noSingletonPartitionBlockCount,
            Fintype.card_coe]
          rw [Finset.sum_filter]

/-- The unnormalised total absolute Möbius weight at fixed incidence
excess. -/
noncomputable def partitionPairMobiusWeight (r g : ℕ) : ℝ :=
  ∑ ρ : NoSingletonLabelPartition r,
    ∑ σ : NoSingletonLabelPartition r,
      if incidenceExcess ρ.1 σ.1 = g then
        |(partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ)| else 0

theorem partitionPairMobiusWeight_nonneg (r g : ℕ) :
    0 ≤ partitionPairMobiusWeight r g := by
  apply Finset.sum_nonneg
  intro ρ hρ
  apply Finset.sum_nonneg
  intro σ hσ
  split_ifs <;> positivity

/-- Exact block-count grouping of the pair weight. -/
theorem partitionPairMobiusWeight_eq_grouped (r g : ℕ) :
    partitionPairMobiusWeight r g =
      ∑ p ∈ Finset.range (r + 1),
        ∑ q ∈ Finset.range (r + 1),
          if r - p - q = g then
            onePartitionMobiusWeight r p * onePartitionMobiusWeight r q
          else 0 := by
  classical
  let X := NoSingletonLabelPartition r
  let grade : X → ℕ := fun P ↦ noSingletonPartitionBlockCount P
  let w : X → ℝ := fun P ↦ |(partitionMobius P.1 : ℝ)|
  have hgrade : ∀ P : X, grade P ≤ r := fun P ↦ card_parts_le_labels P.1
  rw [partitionPairMobiusWeight]
  simp only [abs_mul]
  simp_rw [onePartitionMobiusWeight_eq_grade_sum]
  change (∑ ρ : X, ∑ σ : X,
      if incidenceExcess ρ.1 σ.1 = g then w ρ * w σ else 0) = _
  rw [sum_eq_sum_range_grade r grade hgrade]
  apply Finset.sum_congr rfl
  intro p hp
  let W : ℕ → ℝ := fun q ↦
    ∑ P : X, if grade P = q then w P else 0
  have hinner : ∀ (ρ : X), grade ρ = p →
      (∑ σ : X,
          if incidenceExcess ρ.1 σ.1 = g then w ρ * w σ else 0) =
        ∑ q ∈ Finset.range (r + 1),
          if r - p - q = g then w ρ * W q else 0 := by
    intro ρ hρp
    rw [sum_eq_sum_range_grade r grade hgrade]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hgq : r - p - q = g
    · rw [if_pos hgq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      by_cases hσq : grade σ = q
      · have hexcess : incidenceExcess ρ.1 σ.1 = r - p - q := by
          rw [incidenceExcess]
          change r - grade ρ - grade σ = r - p - q
          rw [hρp, hσq]
        simp [hσq, hexcess, hgq]
      · simp [hσq]
    · rw [if_neg hgq]
      apply Finset.sum_eq_zero
      intro σ hσ
      by_cases hσq : grade σ = q
      · have hexcess : incidenceExcess ρ.1 σ.1 = r - p - q := by
          rw [incidenceExcess]
          change r - grade ρ - grade σ = r - p - q
          rw [hρp, hσq]
        simp [hσq, hexcess, hgq]
      · simp [hσq]
  change (∑ ρ : X, if grade ρ = p then
      (∑ σ : X, if incidenceExcess ρ.1 σ.1 = g then w ρ * w σ else 0)
    else 0) =
      ∑ q ∈ Finset.range (r + 1),
        if r - p - q = g then W p * W q else 0
  calc
    (∑ ρ : X, if grade ρ = p then
        (∑ σ : X,
          if incidenceExcess ρ.1 σ.1 = g then w ρ * w σ else 0)
      else 0) =
        ∑ ρ : X, if grade ρ = p then
          (∑ q ∈ Finset.range (r + 1),
            if r - p - q = g then w ρ * W q else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      by_cases hρp : grade ρ = p
      · simp only [hρp, if_true]
        exact hinner ρ hρp
      · simp [hρp]
    _ = ∑ q ∈ Finset.range (r + 1),
        if r - p - q = g then W p * W q else 0 := by
      rw [show (∑ ρ : X, if grade ρ = p then
          (∑ q ∈ Finset.range (r + 1),
            if r - p - q = g then w ρ * W q else 0) else 0) =
          ∑ ρ : X, ∑ q ∈ Finset.range (r + 1),
            if grade ρ = p then
              (if r - p - q = g then w ρ * W q else 0) else 0 by
        apply Finset.sum_congr rfl
        intro ρ hρ
        by_cases hρp : grade ρ = p <;> simp [hρp]]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hgq : r - p - q = g
      · simp only [hgq, if_true]
        rw [show (∑ ρ : X, if grade ρ = p then w ρ * W q else 0) =
            (∑ ρ : X, if grade ρ = p then w ρ else 0) * W q by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ρ hρ
          by_cases hρp : grade ρ = p <;> simp [hρp]]
      · simp [hgq]

/-! ## Explicit aggregate estimates -/

theorem onePartitionMobiusWeight_eq_zero_of_lt_two_mul {r p : ℕ}
    (hrp : r < 2 * p) :
    onePartitionMobiusWeight r p = 0 := by
  classical
  rw [onePartitionMobiusWeight]
  apply Finset.sum_eq_zero
  intro P hP
  have hle := two_mul_card_parts_le_of_noSingleton P.1 P.2.1
  rw [P.2.2] at hle
  omega

/-- The elementary factorial estimate `r^r ≤ 3^r r!`. -/
theorem pow_self_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  have hseries := Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
  have hexp : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
    rw [show (r : ℝ) = (r : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le r
  have hdiv := hseries.trans hexp
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp hdiv

/-- The factorial ratio left after ordering two block sets. -/
theorem factorial_le_pow_mul_two_pow_mul_factorials {r p q g : ℕ}
    (hsum : p + q + g = r) :
    r.factorial ≤ r ^ g * 2 ^ (p + q) * p.factorial * q.factorial := by
  have hg : g ≤ r := by omega
  have hdesc := Nat.descFactorial_le_pow r g
  have hfactor := Nat.factorial_mul_descFactorial hg
  have hchoose := Nat.choose_le_two_pow (p + q) q
  have hadd := Nat.add_choose_mul_factorial_mul_factorial p q
  calc
    r.factorial = (r - g).factorial * r.descFactorial g := hfactor.symm
    _ ≤ (r - g).factorial * r ^ g :=
      Nat.mul_le_mul_left _ hdesc
    _ = (p + q).factorial * r ^ g := by
      congr 2
      omega
    _ = ((p + q).choose q * p.factorial * q.factorial) * r ^ g := by
      rw [hadd]
    _ ≤ (2 ^ (p + q) * p.factorial * q.factorial) * r ^ g := by
      gcongr
    _ = r ^ g * 2 ^ (p + q) * p.factorial * q.factorial := by ring

/-- A single pair of block counts at excess `g`.  The exponential factor
`18^r` is harmless because it is paired later with a uniformly small
activity ratio. -/
theorem normalized_onePartitionMobiusWeight_mul_le {r p q g : ℕ}
    (hr : 1 ≤ r) (hp : 2 * p ≤ r) (hq : 2 * q ≤ r)
    (hsum : p + q + g = r) :
    onePartitionMobiusWeight r p * onePartitionMobiusWeight r q /
        (r.factorial : ℝ) ≤
      (18 : ℝ) ^ r * (r : ℝ) ^ (3 * g) := by
  have hp_le : p ≤ r := by omega
  have hq_le : q ≤ r := by omega
  have hpowp : (p : ℝ) ^ r ≤
      (3 : ℝ) ^ r * (r.factorial : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp_le) r).trans
      (pow_self_le_three_pow_mul_factorial r)
  have hpowq : (q : ℝ) ^ r ≤
      (3 : ℝ) ^ r * (r.factorial : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq_le) r).trans
      (pow_self_le_three_pow_mul_factorial r)
  have hpbound := onePartitionMobiusWeight_le (r := r) (p := p)
  have hqbound := onePartitionMobiusWeight_le (r := r) (p := q)
  have hwp : onePartitionMobiusWeight r p ≤
      (r : ℝ) ^ (r - 2 * p) *
        ((3 : ℝ) ^ r * (r.factorial : ℝ)) /
          (p.factorial : ℝ) := by
    exact hpbound.trans (by gcongr)
  have hwq : onePartitionMobiusWeight r q ≤
      (r : ℝ) ^ (r - 2 * q) *
        ((3 : ℝ) ^ r * (r.factorial : ℝ)) /
          (q.factorial : ℝ) := by
    exact hqbound.trans (by gcongr)
  have hratio : (r.factorial : ℝ) /
      ((p.factorial : ℝ) * (q.factorial : ℝ)) ≤
        (r : ℝ) ^ g * (2 : ℝ) ^ (p + q) := by
    rw [div_le_iff₀ (by positivity :
      (0 : ℝ) < (p.factorial : ℝ) * (q.factorial : ℝ))]
    exact_mod_cast (by
      simpa [mul_assoc] using
        factorial_le_pow_mul_two_pow_mul_factorials hsum)
  have hdef : (r - 2 * p) + (r - 2 * q) = 2 * g := by omega
  have hpq : p + q ≤ r := by omega
  calc
    onePartitionMobiusWeight r p * onePartitionMobiusWeight r q /
        (r.factorial : ℝ) ≤
      (((r : ℝ) ^ (r - 2 * p) *
          ((3 : ℝ) ^ r * (r.factorial : ℝ)) /
            (p.factorial : ℝ)) *
        ((r : ℝ) ^ (r - 2 * q) *
          ((3 : ℝ) ^ r * (r.factorial : ℝ)) /
            (q.factorial : ℝ))) /
          (r.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hwp hwq (onePartitionMobiusWeight_nonneg r q)
        (by positivity)
    _ = (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
        ((r.factorial : ℝ) /
          ((p.factorial : ℝ) * (q.factorial : ℝ))) := by
      have hrpow : (r : ℝ) ^ (r - 2 * p) *
          (r : ℝ) ^ (r - 2 * q) = (r : ℝ) ^ (2 * g) := by
        rw [← pow_add, hdef]
      have hthree : (3 : ℝ) ^ r * (3 : ℝ) ^ r = (9 : ℝ) ^ r := by
        rw [← mul_pow]
        norm_num
      field_simp
      calc
        (r : ℝ) ^ (r - 2 * p) * ((3 : ℝ) ^ r) ^ 2 *
            (r : ℝ) ^ (r - 2 * q) =
            ((r : ℝ) ^ (r - 2 * p) * (r : ℝ) ^ (r - 2 * q)) *
              ((3 : ℝ) ^ r * (3 : ℝ) ^ r) := by ring
        _ = (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r := by
          rw [hrpow, hthree]
    _ ≤ (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
        ((r : ℝ) ^ g * (2 : ℝ) ^ (p + q)) := by
      gcongr
    _ ≤ (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
        ((r : ℝ) ^ g * (2 : ℝ) ^ r) := by
      let C : ℝ := (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
        (r : ℝ) ^ g
      have htwo : (2 : ℝ) ^ (p + q) ≤ (2 : ℝ) ^ r := by
        exact pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hpq)
      calc
        (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
            ((r : ℝ) ^ g * (2 : ℝ) ^ (p + q)) =
            C * (2 : ℝ) ^ (p + q) := by ring
        _ ≤ C * (2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left htwo (by positivity)
        _ = (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
            ((r : ℝ) ^ g * (2 : ℝ) ^ r) := by ring
    _ = (18 : ℝ) ^ r * (r : ℝ) ^ (3 * g) := by
      have heighteen : (9 : ℝ) ^ r * (2 : ℝ) ^ r =
          (18 : ℝ) ^ r := by
        rw [← mul_pow]
        norm_num
      have hrpow : (r : ℝ) ^ (2 * g) * (r : ℝ) ^ g =
          (r : ℝ) ^ (3 * g) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (r : ℝ) ^ (2 * g) * (9 : ℝ) ^ r *
            ((r : ℝ) ^ g * (2 : ℝ) ^ r) =
            ((9 : ℝ) ^ r * (2 : ℝ) ^ r) *
              ((r : ℝ) ^ (2 * g) * (r : ℝ) ^ g) := by ring
        _ = _ := by rw [heighteen, hrpow]

/-- Looser than the paper's displayed partition-weight lemma by the explicit
factor `(r+1)^2 18^r`, but strong enough for the same truncation argument. -/
theorem normalized_partitionPairMobiusWeight_le {r g : ℕ} (hr : 1 ≤ r) :
    partitionPairMobiusWeight r g / (r.factorial : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
        (r : ℝ) ^ (3 * g) := by
  rw [partitionPairMobiusWeight_eq_grouped, Finset.sum_div]
  calc
    (∑ p ∈ Finset.range (r + 1),
        (∑ q ∈ Finset.range (r + 1),
          if r - p - q = g then
            onePartitionMobiusWeight r p * onePartitionMobiusWeight r q
          else 0) / (r.factorial : ℝ)) ≤
      ∑ p ∈ Finset.range (r + 1),
        ∑ q ∈ Finset.range (r + 1),
          ((18 : ℝ) ^ r * (r : ℝ) ^ (3 * g)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro q hq
      by_cases hex : r - p - q = g
      · rw [if_pos hex]
        by_cases hpvalid : 2 * p ≤ r
        · by_cases hqvalid : 2 * q ≤ r
          · apply normalized_onePartitionMobiusWeight_mul_le hr hpvalid hqvalid
            omega
          · have hz := onePartitionMobiusWeight_eq_zero_of_lt_two_mul
              (r := r) (p := q) (by omega)
            rw [hz, mul_zero, zero_div]
            positivity
        · have hz := onePartitionMobiusWeight_eq_zero_of_lt_two_mul
            (r := r) (p := p) (by omega)
          rw [hz, zero_mul, zero_div]
          positivity
      · rw [if_neg hex, zero_div]
        positivity
    _ = ((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
        (r : ℝ) ^ (3 * g) := by
      simp [pow_two]
      ring

end LatinRectangles
