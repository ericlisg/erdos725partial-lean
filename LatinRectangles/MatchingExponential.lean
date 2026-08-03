import LatinRectangles.InjectionPresentation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Analytic matching exponential formula

The ordered hard-core moments are first identified exactly with the
subset presentation of the matching polynomial.  This file then promotes
the formal moment--cumulant differential equation to an analytic identity
under the geometric cluster bound.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The normalized ordered hard-core moment is exactly the coefficient in
the direct subset presentation of the matching polynomial. -/
theorem hardCoreMomentCoefficient_matching_eq {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    hardCoreMomentCoefficient matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E z) r =
      z ^ r * matchingSubsetCoefficient E r := by
  unfold hardCoreMomentCoefficient
  rw [hardCoreMoment_matching_eq,
    orderedMatchingSum_eq_factorial_mul_matchingSubsetCoefficient]
  have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Homogeneity of the normalized connected matching coefficient. -/
theorem hardCoreClusterCoefficient_matching_scale {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    hardCoreClusterCoefficient matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E z) r =
      z ^ r * hardCoreClusterCoefficient matchingCellIncompatible
        matchingCellIncompatible_symmetric (matchingCellActivity E 1) r := by
  unfold hardCoreClusterCoefficient
  rw [connectedActivity_matchingCellActivity_scale]
  ring

/-- Connected coefficient at unit activity scale. -/
noncomputable def matchingClusterCoefficient {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : ℝ :=
  hardCoreClusterCoefficient matchingCellIncompatible
    matchingCellIncompatible_symmetric (matchingCellActivity E 1) r

/-- Exact coefficientwise moment--cumulant recurrence for the matching
polynomial coefficients. -/
theorem matching_isMomentCumulantRecurrence {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IsMomentCumulantRecurrence (matchingSubsetCoefficient E)
      (matchingClusterCoefficient E) := by
  intro r
  have hr := hardCore_isMomentCumulantRecurrence
    matchingCellIncompatible matchingCellIncompatible_symmetric
    (matchingCellActivity E 1) r
  simpa only [hardCoreMomentCoefficient_matching_eq, one_pow, one_mul,
    matchingClusterCoefficient] using hr

/-- Matching coefficients vanish above the size of the square matrix. -/
theorem matchingSubsetCoefficient_eq_zero_of_lt {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (h : n < r) :
    matchingSubsetCoefficient E r = 0 := by
  unfold matchingSubsetCoefficient
  have hp : (Finset.univ : Finset (Fin n)).powersetCard r = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using h
  rw [hp]
  simp

/-- The absolute value of a signed connected coefficient is bounded by
the corresponding unsigned cluster term. -/
theorem abs_matchingClusterCoefficient_le_absoluteClusterTerm {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    |matchingClusterCoefficient E r| ≤
      absoluteClusterTerm matchingCellIncompatible
        matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E 1 p|) r := by
  classical
  let F : (Fin r → MatchingCell n) → ℝ := fun x ↦
    (((ursellCoefficient
      (tupleRelationGraph matchingCellIncompatible
        matchingCellIncompatible_symmetric x) : ℤ) : ℝ)) *
      ∏ i, E (x i).1 (x i).2
  have hsum : |∑ x : Fin r → MatchingCell n, F x| ≤
      ∑ x : Fin r → MatchingCell n,
        |((ursellCoefficient
          (tupleRelationGraph matchingCellIncompatible
            matchingCellIncompatible_symmetric x) : ℤ) : ℝ)| *
          ∏ i, |E (x i).1 (x i).2| := by
    calc
      |∑ x : Fin r → MatchingCell n, F x| ≤
          ∑ x : Fin r → MatchingCell n, |F x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        unfold F
        rw [abs_mul, Finset.abs_prod]
  unfold matchingClusterCoefficient hardCoreClusterCoefficient
  unfold connectedActivity connectedActivityOnType absoluteClusterTerm
  simp only [matchingCellActivity, one_mul]
  have hfac : 0 < (r.factorial : ℝ) := by positivity
  calc
    |(∑ x : Fin r → MatchingCell n,
        (((ursellCoefficient
          (tupleRelationGraph matchingCellIncompatible
            matchingCellIncompatible_symmetric x) : ℤ) : ℝ)) *
          ∏ i, E (x i).1 (x i).2) / (r.factorial : ℝ)| =
      (1 / (r.factorial : ℝ)) *
        |∑ x : Fin r → MatchingCell n, F x| := by
          rw [abs_div, abs_of_pos hfac]
          dsimp only [F]
          ring
    _ ≤ (1 / (r.factorial : ℝ)) *
        ∑ x : Fin r → MatchingCell n,
          |((ursellCoefficient
            (tupleRelationGraph matchingCellIncompatible
              matchingCellIncompatible_symmetric x) : ℤ) : ℝ)| *
            ∏ i, |E (x i).1 (x i).2| :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Explicit geometric bound for the signed matching cumulants. -/
theorem abs_matchingClusterCoefficient_le_geometric {n r : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hr : 1 ≤ r) :
    |matchingClusterCoefficient E r| ≤
      3 * ((n : ℝ) * s) * (6 * s) ^ (r - 1) := by
  calc
    |matchingClusterCoefficient E r| ≤
        absoluteClusterTerm matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (fun p ↦ |matchingCellActivity E 1 p|) r :=
      abs_matchingClusterCoefficient_le_absoluteClusterTerm E
    _ ≤ 3 * (|1| * (n : ℝ) * s) * (6 * |1| * s) ^ (r - 1) :=
      absoluteMatchingClusterTerm_le h hs 1 hr
    _ = 3 * ((n : ℝ) * s) * (6 * s) ^ (r - 1) := by
      norm_num

/-! ## Analytic exponentiation of the matching series -/

/-- The finite matching polynomial, presented as its ordinary coefficient
series.  This is an exponential generating function already because the
factorials were divided out in `matchingSubsetCoefficient`. -/
noncomputable def matchingMomentSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  ∑' r : ℕ, matchingSubsetCoefficient E r * x ^ r

/-- The connected matching series, with its (irrelevant) degree-zero term
omitted. -/
noncomputable def matchingCumulantSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, matchingClusterCoefficient E (k + 1) * x ^ (k + 1)

/-- Termwise derivative of `matchingCumulantSeries`. -/
noncomputable def matchingCumulantDerivativeSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (matchingClusterCoefficient E (k + 1) * (k + 1 : ℝ)) * x ^ k

theorem matchingSubsetCoefficient_zero {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    matchingSubsetCoefficient E 0 = 1 := by
  have h := hardCoreMomentCoefficient_matching_eq (r := 0) E 1
  have hall (x : Fin 0 → MatchingCell n) :
      tupleRelationGraph matchingCellIncompatible
          matchingCellIncompatible_symmetric x = ⊥ := by
    apply (tupleRelationGraph_matching_eq_bot_iff x).mpr
    exact ⟨Function.injective_of_subsingleton (fun i ↦ (x i).1),
      Function.injective_of_subsingleton (fun i ↦ (x i).2)⟩
  simpa [hardCoreMomentCoefficient, hardCoreMoment, matchingCellActivity,
    hall] using h.symm

/-- The moment series is finite and is exactly the direct matching
partition function. -/
theorem matchingMomentSeries_eq_directMatchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    matchingMomentSeries E x = directMatchingPartition E x := by
  rw [matchingMomentSeries, tsum_eq_sum (s := Finset.range (n + 1))]
  · simpa [mul_comm] using
      (directMatchingPartition_eq_sum_matchingSubsetCoefficient E x).symm
  · intro r hr
    have hnr : n < r := by
      simpa only [Finset.mem_range, not_lt] using hr
    rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul]

theorem matchingMomentSeries_zero {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    matchingMomentSeries E 0 = 1 := by
  rw [matchingMomentSeries_eq_directMatchingPartition]
  rw [directMatchingPartition_eq_sum_matchingSubsetCoefficient]
  rw [Finset.sum_eq_single 0]
  · simp [matchingSubsetCoefficient_zero]
  · intro r hr hr0
    simp [zero_pow hr0]
  · simp

theorem matchingCumulantSeries_zero {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    matchingCumulantSeries E 0 = 0 := by
  unfold matchingCumulantSeries
  simp

private theorem summable_succ_mul_pow_of_nonneg_lt_one {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hlinear : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) :=
    summable_geometric_of_norm_lt_one hnorm
  convert hlinear.add hgeom using 1
  ext k
  ring

private theorem norm_matchingCumulantDerivativeTerm_le {n k : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ y : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hy : y ∈ Set.Ioo (-2 : ℝ) 2) :
    ‖(matchingClusterCoefficient E (k + 1) * (k + 1 : ℝ)) * y ^ k‖ ≤
      (3 * ((n : ℝ) * s)) * ((k + 1 : ℝ) * (12 * s) ^ k) := by
  have hb := abs_matchingClusterCoefficient_le_geometric h hs
    (r := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hb' : |matchingClusterCoefficient E (k + 1)| ≤
      3 * ((n : ℝ) * s) * (6 * s) ^ k := by
    simpa only [Nat.add_sub_cancel] using hb
  have hyabs : |y| ≤ 2 := le_of_lt (abs_lt.mpr hy)
  have hk0 : 0 ≤ (k + 1 : ℝ) := by positivity
  calc
    ‖(matchingClusterCoefficient E (k + 1) * (k + 1 : ℝ)) * y ^ k‖ =
        |matchingClusterCoefficient E (k + 1)| * (k + 1 : ℝ) * |y| ^ k := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow]
          rw [abs_of_nonneg hk0]
    _ ≤ (3 * ((n : ℝ) * s) * (6 * s) ^ k) *
        (k + 1 : ℝ) * 2 ^ k := by
          gcongr
    _ = (3 * ((n : ℝ) * s)) *
        ((k + 1 : ℝ) * (12 * s) ^ k) := by
      have hp : (6 * s) ^ k * 2 ^ k = (12 * s) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      calc
        (3 * ((n : ℝ) * s) * (6 * s) ^ k) *
            (k + 1 : ℝ) * 2 ^ k =
            3 * ((n : ℝ) * s) * (k + 1 : ℝ) *
              ((6 * s) ^ k * 2 ^ k) := by ring
        _ = 3 * ((n : ℝ) * s) * (k + 1 : ℝ) *
              (12 * s) ^ k := by rw [hp]
        _ = 3 * ((n : ℝ) * s) *
              ((k + 1 : ℝ) * (12 * s) ^ k) := by ring

set_option maxHeartbeats 800000 in
/-- On the fixed interval `(-2,2)`, the derivatives of the connected
series have a summable geometric majorant.  The slightly stronger
hypothesis `12 s < 1` leaves uniform room around the evaluation point
`x = 1`. -/
theorem hasDerivAt_matchingCumulantSeries {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (matchingCumulantSeries E)
      (matchingCumulantDerivativeSeries E x) x := by
  let u : ℕ → ℝ := fun k ↦
    (3 * ((n : ℝ) * s)) * ((k + 1 : ℝ) * (12 * s) ^ k)
  let f : ℕ → ℝ → ℝ := fun k y ↦
    matchingClusterCoefficient E (k + 1) * y ^ (k + 1)
  let f' : ℕ → ℝ → ℝ := fun k y ↦
    (matchingClusterCoefficient E (k + 1) * (k + 1 : ℝ)) * y ^ k
  have hq0 : 0 ≤ 12 * s := mul_nonneg (by norm_num) hs
  have hu : Summable u :=
    (summable_succ_mul_pow_of_nonneg_lt_one hq0 hq).mul_left
      (3 * ((n : ℝ) * s))
  have hzero : Summable (fun k : ℕ ↦
      f k 0) := by
    dsimp only [f]
    simpa using (summable_zero : Summable (fun _k : ℕ ↦ (0 : ℝ)))
  have hf (k : ℕ) (y : ℝ) : HasDerivAt (f k) (f' k y) y := by
    dsimp only [f, f']
    convert ((hasDerivAt_pow (k + 1) y).const_mul
      (matchingClusterCoefficient E (k + 1))) using 1
    all_goals simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    all_goals ring
  have hraw : HasDerivAt (fun y ↦ ∑' k, f k y) (∑' k, f' k x) x :=
    hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
      (t := Set.Ioo (-2 : ℝ) 2) (y₀ := (0 : ℝ))
      hu isOpen_Ioo isPreconnected_Ioo
      (fun k y _hy ↦ hf k y)
      (fun k y hy ↦ by
        dsimp only [f']
        exact norm_matchingCumulantDerivativeTerm_le h hs hy)
      (by norm_num) hzero hx
  simpa only [matchingCumulantSeries, matchingCumulantDerivativeSeries,
      f, f'] using hraw

theorem summable_norm_matchingCumulantDerivativeTerm {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    Summable (fun k : ℕ ↦
      ‖(matchingClusterCoefficient E (k + 1) * (k + 1 : ℝ)) * x ^ k‖) := by
  have hq0 : 0 ≤ 12 * s := mul_nonneg (by norm_num) hs
  have hu : Summable (fun k : ℕ ↦
      (3 * ((n : ℝ) * s)) * ((k + 1 : ℝ) * (12 * s) ^ k)) :=
    (summable_succ_mul_pow_of_nonneg_lt_one hq0 hq).mul_left
      (3 * ((n : ℝ) * s))
  exact hu.of_norm_bounded fun k ↦
    (by simpa only [Real.norm_eq_abs, abs_abs] using
      norm_matchingCumulantDerivativeTerm_le (k := k) h hs hx)

/-- Termwise derivative of the finite moment series. -/
noncomputable def matchingMomentDerivativeSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℝ :=
  ∑' r : ℕ,
    (matchingSubsetCoefficient E r * (r : ℝ)) * x ^ (r - 1)

private theorem summable_matchingMomentTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    Summable (fun r : ℕ ↦ matchingSubsetCoefficient E r * x ^ r) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro r hr
  have hnr : n < r := by
    simpa only [Finset.mem_range, not_lt] using hr
  rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul]

private theorem summable_matchingMomentDerivativeTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    Summable (fun r : ℕ ↦
      (matchingSubsetCoefficient E r * (r : ℝ)) * x ^ (r - 1)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro r hr
  have hnr : n < r := by
    simpa only [Finset.mem_range, not_lt] using hr
  rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul, zero_mul]

theorem hasDerivAt_matchingMomentSeries {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    HasDerivAt (matchingMomentSeries E)
      (matchingMomentDerivativeSeries E x) x := by
  have hfun : matchingMomentSeries E = fun y : ℝ ↦
      ∑ r ∈ Finset.range (n + 1), matchingSubsetCoefficient E r * y ^ r := by
    funext y
    unfold matchingMomentSeries
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    intro r hr
    have hnr : n < r := by
      simpa only [Finset.mem_range, not_lt] using hr
    rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul]
  rw [hfun]
  have hfinite := HasDerivAt.fun_sum (u := Finset.range (n + 1))
    (fun r hr ↦
      (hasDerivAt_pow r x).const_mul (matchingSubsetCoefficient E r))
  convert hfinite using 1
  unfold matchingMomentDerivativeSeries
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro r hr
    ring
  · intro r hr
    have hnr : n < r := by
      simpa only [Finset.mem_range, not_lt] using hr
    rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul, zero_mul]

private theorem matchingMomentDerivativeSeries_eq_shift {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    matchingMomentDerivativeSeries E x =
      ∑' k : ℕ, (matchingSubsetCoefficient E (k + 1) * (k + 1 : ℝ)) * x ^ k := by
  unfold matchingMomentDerivativeSeries
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · rw [tsum_eq_sum (s := Finset.range n)]
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, add_zero]
    · intro k hk
      have hnk : n < k + 1 := by
        have : n ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
        omega
      rw [matchingSubsetCoefficient_eq_zero_of_lt E hnk, zero_mul, zero_mul]
  · intro r hr
    have hnr : n < r := by
      simpa only [Finset.mem_range, not_lt] using hr
    rw [matchingSubsetCoefficient_eq_zero_of_lt E hnr, zero_mul, zero_mul]

/-- The analytic moment series satisfies the same differential equation as
its formal power series: `A' = B' A`. -/
theorem matchingMomentSeries_ode {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    matchingMomentDerivativeSeries E x =
      matchingCumulantDerivativeSeries E x * matchingMomentSeries E x := by
  rw [matchingMomentDerivativeSeries_eq_shift]
  unfold matchingCumulantDerivativeSeries matchingMomentSeries
  have hd := summable_norm_matchingCumulantDerivativeTerm h hs hq hx
  have ha := (summable_matchingMomentTerm E x).norm
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hd ha]
  symm
  apply tsum_congr
  intro m
  have hrec := matching_isMomentCumulantRecurrence E m
  calc
    ∑ ij ∈ Finset.antidiagonal m,
        ((matchingClusterCoefficient E (ij.1 + 1) * (ij.1 + 1 : ℝ)) *
          x ^ ij.1) *
          (matchingSubsetCoefficient E ij.2 * x ^ ij.2) =
      (∑ ij ∈ Finset.antidiagonal m,
        (matchingClusterCoefficient E (ij.1 + 1) * (ij.1 + 1 : ℝ)) *
          matchingSubsetCoefficient E ij.2) * x ^ m := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hadd : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
        rw [← hadd, pow_add]
        ring
    _ = (matchingSubsetCoefficient E (m + 1) * (m + 1 : ℝ)) *
        x ^ m := by rw [← hrec]

/-- Exact analytic exponential formula throughout the interval on which
the geometric cluster majorant converges uniformly. -/
theorem matchingMomentSeries_eq_exp_cumulant {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    matchingMomentSeries E x = Real.exp (matchingCumulantSeries E x) := by
  let A : ℝ → ℝ := matchingMomentSeries E
  let H : ℝ → ℝ := fun y ↦
    A y * Real.exp (-matchingCumulantSeries E y)
  have hH (y : ℝ) (hy : y ∈ Set.Ioo (-2 : ℝ) 2) :
      HasDerivAt H 0 y := by
    have hA := hasDerivAt_matchingMomentSeries E y
    have hB := hasDerivAt_matchingCumulantSeries h hs hq hy
    have hprod := hA.mul hB.neg.exp
    convert hprod using 1
    rw [matchingMomentSeries_ode h hs hq hy]
    ring
  have hconst : H x = H 0 := by
    apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    · intro y hy
      exact (hH y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      exact (hH y hy).deriv
    · exact hx
    · norm_num
  have hunit : matchingMomentSeries E x *
      Real.exp (-matchingCumulantSeries E x) = 1 := by
    simpa only [H, A, matchingMomentSeries_zero,
      matchingCumulantSeries_zero, neg_zero, Real.exp_zero, mul_one]
      using hconst
  calc
    matchingMomentSeries E x = matchingMomentSeries E x *
        (Real.exp (-matchingCumulantSeries E x) *
          Real.exp (matchingCumulantSeries E x)) := by
            rw [← Real.exp_add]
            simp
    _ = (matchingMomentSeries E x *
        Real.exp (-matchingCumulantSeries E x)) *
          Real.exp (matchingCumulantSeries E x) := by ring
    _ = Real.exp (matchingCumulantSeries E x) := by rw [hunit, one_mul]

/-- At unit activity, the direct matching partition function is the
exponential of the absolutely convergent connected-cluster series. -/
theorem directMatchingPartition_one_eq_exp_cluster {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) :
    directMatchingPartition E 1 =
      Real.exp (∑' k : ℕ, matchingClusterCoefficient E (k + 1)) := by
  have hexp := matchingMomentSeries_eq_exp_cumulant h hs hq
    (x := (1 : ℝ)) (by norm_num)
  rw [matchingMomentSeries_eq_directMatchingPartition] at hexp
  simpa [matchingCumulantSeries] using hexp

/-- The real logarithm of the direct matching partition function is the
connected-cluster series.  Positivity is supplied by the exponential
identity, so no conditional choice of a logarithm is involved. -/
theorem log_directMatchingPartition_one_eq_cluster {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hq : 12 * s < 1) :
    Real.log (directMatchingPartition E 1) =
      ∑' k : ℕ, matchingClusterCoefficient E (k + 1) := by
  rw [directMatchingPartition_one_eq_exp_cluster h hs hq, Real.log_exp]

/-! ## Scaled activity and the fixed-`t` form -/

/-- Scaling every matrix activity by a real parameter. -/
def scaledMatchingMatrix {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ z * E i j

/-- The line-norm hypotheses are stable under contraction by a factor in
`[0,1]`. -/
theorem SmallLineNormConditions.scale {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (h : SmallLineNormConditions E s C₀)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    SmallLineNormConditions (scaledMatchingMatrix E z) (z * s) (z * C₀) := by
  constructor
  · intro i
    unfold scaledMatchingMatrix
    rw [← Finset.mul_sum, h.row_sum_zero, mul_zero]
  · intro j
    unfold scaledMatchingMatrix
    rw [← Finset.mul_sum, h.column_sum_zero, mul_zero]
  · intro i j
    have hij := h.shifted_nonneg i j
    calc
      0 ≤ (1 - z) + z * (1 + E i j) :=
        add_nonneg (sub_nonneg.mpr hz1) (mul_nonneg hz0 hij)
      _ = 1 + scaledMatchingMatrix E z i j := by
        unfold scaledMatchingMatrix
        ring
  · intro i j
    unfold scaledMatchingMatrix
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_left (h.entry_abs_le i j) hz0
  · intro i
    unfold scaledMatchingMatrix
    simp_rw [abs_mul, abs_of_nonneg hz0]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row_l1_le i) hz0
  · intro j
    unfold scaledMatchingMatrix
    simp_rw [abs_mul, abs_of_nonneg hz0]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.column_l1_le j) hz0

theorem matchingSubsetCoefficient_scaled {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    matchingSubsetCoefficient (scaledMatchingMatrix E z) r =
      z ^ r * matchingSubsetCoefficient E r := by
  have hunit := hardCoreMomentCoefficient_matching_eq
    (r := r) (scaledMatchingMatrix E z) 1
  have hz := hardCoreMomentCoefficient_matching_eq (r := r) E z
  have hact : matchingCellActivity (scaledMatchingMatrix E z) 1 =
      matchingCellActivity E z := by
    funext p
    unfold matchingCellActivity scaledMatchingMatrix
    ring
  calc
    matchingSubsetCoefficient (scaledMatchingMatrix E z) r =
        hardCoreMomentCoefficient matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (matchingCellActivity (scaledMatchingMatrix E z) 1) r := by
            simpa using hunit.symm
    _ = hardCoreMomentCoefficient matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (matchingCellActivity E z) r := by
            rw [hact]
    _ = z ^ r * matchingSubsetCoefficient E r := hz

theorem matchingClusterCoefficient_scaled {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    matchingClusterCoefficient (scaledMatchingMatrix E z) r =
      z ^ r * matchingClusterCoefficient E r := by
  have hact : matchingCellActivity (scaledMatchingMatrix E z) 1 =
      matchingCellActivity E z := by
    funext p
    unfold matchingCellActivity scaledMatchingMatrix
    ring
  unfold matchingClusterCoefficient
  rw [hact]
  exact hardCoreClusterCoefficient_matching_scale (r := r) E z

theorem directMatchingPartition_scaled {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    directMatchingPartition (scaledMatchingMatrix E z) 1 =
      directMatchingPartition E z := by
  rw [directMatchingPartition_eq_sum_matchingSubsetCoefficient,
    directMatchingPartition_eq_sum_matchingSubsetCoefficient]
  apply Finset.sum_congr rfl
  intro r hr
  rw [matchingSubsetCoefficient_scaled]
  simp

/-- Analytic exponential formula at any contracted activity `z`.  Its
smallness hypothesis is scale-sensitive (`12 z s < 1`). -/
theorem directMatchingPartition_eq_exp_cluster_scaled {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hq : 12 * (z * s) < 1) :
    directMatchingPartition E z =
      Real.exp (∑' k : ℕ,
        z ^ (k + 1) * matchingClusterCoefficient E (k + 1)) := by
  have hscaled := h.scale hz0 hz1
  have hsScaled : 0 ≤ z * s := mul_nonneg hz0 hs
  have hexp := directMatchingPartition_one_eq_exp_cluster
    hscaled hsScaled hq
  rw [directMatchingPartition_scaled] at hexp
  convert hexp using 1
  apply congrArg Real.exp
  apply tsum_congr
  intro k
  rw [matchingClusterCoefficient_scaled]

theorem directMatchingPartition_scaled_pos {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hq : 12 * (z * s) < 1) :
    0 < directMatchingPartition E z := by
  rw [directMatchingPartition_eq_exp_cluster_scaled h hs hz0 hz1 hq]
  exact Real.exp_pos _

theorem log_directMatchingPartition_eq_cluster_scaled {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hq : 12 * (z * s) < 1) :
    Real.log (directMatchingPartition E z) =
      ∑' k : ℕ,
        z ^ (k + 1) * matchingClusterCoefficient E (k + 1) := by
  rw [directMatchingPartition_eq_exp_cluster_scaled h hs hz0 hz1 hq,
    Real.log_exp]

/-- Fixed-`t` logarithmic cluster identity in exactly the normalization
used by `FixedTLogApproximation`. -/
theorem log_matchingPartition_inv_eq_cluster {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht0 : 0 < t) (ht1 : 1 ≤ t) (hq : 12 * (t⁻¹ * s) < 1) :
    0 < matchingPartition E t⁻¹ ∧
      Real.log (matchingPartition E t⁻¹) =
        ∑' k : ℕ,
          t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1) := by
  have hz0 : 0 ≤ t⁻¹ := (inv_pos.mpr ht0).le
  have hz1 : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht1
  rw [matchingPartition_eq_directMatchingPartition]
  exact ⟨directMatchingPartition_scaled_pos h hs hz0 hz1 hq,
    log_directMatchingPartition_eq_cluster_scaled h hs hz0 hz1 hq⟩

/-- A scaled signed cluster coefficient is dominated by the unsigned
cluster term at the same activity. -/
theorem abs_scaled_matchingClusterCoefficient_le {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    |z ^ r * matchingClusterCoefficient E r| ≤
      absoluteClusterTerm matchingCellIncompatible
        matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E z p|) r := by
  have habs := abs_matchingClusterCoefficient_le_absoluteClusterTerm
    (r := r) (scaledMatchingMatrix E z)
  rw [matchingClusterCoefficient_scaled] at habs
  simpa [matchingCellActivity, scaledMatchingMatrix] using habs

/-- Absolute tail of the signed matching-cluster series.  This is the
direct error bound used after retaining its first `N` connected terms. -/
theorem abs_matchingClusterSeries_tail_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (z : ℝ) (hqhalf : 6 * |z| * s ≤ (1 / 2 : ℝ)) (N : ℕ) :
    |∑' k : ℕ,
        z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)| ≤
      6 * (|z| * (n : ℝ) * s) * (6 * |z| * s) ^ N := by
  let f : ℕ → ℝ := fun k ↦
    z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)
  let g : ℕ → ℝ := fun k ↦
    absoluteClusterTerm matchingCellIncompatible
      matchingCellIncompatible_symmetric
      (fun p ↦ |matchingCellActivity E z p|) (N + k + 1)
  have hq : 6 * |z| * s < 1 := lt_of_le_of_lt hqhalf (by norm_num)
  have hg0 := summable_absoluteMatchingClusterTerm h hs z hq
  have hg : Summable g := by
    simpa only [g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).mpr hg0
  have hfg (k : ℕ) : |f k| ≤ g k := by
    dsimp only [f, g]
    exact abs_scaled_matchingClusterCoefficient_le E z
  have hfnorm : Summable (fun k ↦ |f k|) := by
    apply hg.of_norm_bounded
    intro k
    simpa only [Real.norm_eq_abs, abs_abs] using hfg k
  calc
    |∑' k : ℕ,
        z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)| =
        ‖∑' k, f k‖ := by simp only [f, Real.norm_eq_abs]
    _ ≤ ∑' k, |f k| := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' k, g k := hfnorm.tsum_le_tsum hfg hg
    _ ≤ 6 * (|z| * (n : ℝ) * s) * (6 * |z| * s) ^ N := by
      exact tsum_absoluteMatchingClusterTerm_tail_le h hs z hqhalf N

/-- For every `t ≥ n/2`, the paper's standard hypothesis `32 s ≤ n`
simultaneously supplies positivity, the exact logarithmic cluster identity,
and the geometric tail estimate. -/
theorem fixedT_log_cluster_identity_and_tail {n N : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 2 ≤ n) (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hsmall : 32 * s ≤ (n : ℝ)) (ht : (n : ℝ) / 2 ≤ t) :
    0 < matchingPartition E t⁻¹ ∧
      Real.log (matchingPartition E t⁻¹) =
        ∑' k : ℕ,
          t⁻¹ ^ (k + 1) * matchingClusterCoefficient E (k + 1) ∧
      |∑' k : ℕ,
          t⁻¹ ^ (N + k + 1) *
            matchingClusterCoefficient E (N + k + 1)| ≤
        6 * (|t⁻¹| * (n : ℝ) * s) * (6 * |t⁻¹| * s) ^ N := by
  have hnR : (0 : ℝ) < n := by positivity
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ t := by nlinarith
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num) ht1
  have hinv : t⁻¹ ≤ 2 / (n : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ ht0).2
    rw [show (2 / (n : ℝ)) * t = (2 * t) / (n : ℝ) by ring]
    exact (le_div_iff₀ hnR).2 (by nlinarith)
  have hzs : t⁻¹ * s ≤ (2 / (n : ℝ)) * s :=
    mul_le_mul_of_nonneg_right hinv hs
  have h24 : 24 * s < (n : ℝ) := by nlinarith
  have hq : 12 * (t⁻¹ * s) < 1 := by
    calc
      12 * (t⁻¹ * s) ≤ 12 * ((2 / (n : ℝ)) * s) := by gcongr
      _ = (24 * s) / (n : ℝ) := by ring
      _ < 1 := (div_lt_one hnR).2 h24
  have hqhalf : 6 * |t⁻¹| * s ≤ (1 / 2 : ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc
      6 * t⁻¹ * s ≤ 6 * (2 / (n : ℝ)) * s := by gcongr
      _ = (12 * s) / (n : ℝ) := by ring
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ hnR).2
        nlinarith
  have hlog := log_matchingPartition_inv_eq_cluster h hs ht0 ht1 hq
  exact ⟨hlog.1, hlog.2,
    abs_matchingClusterSeries_tail_le h hs t⁻¹ hqhalf N⟩

end LatinRectangles
