import LatinRectangles.PartialPermutation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The lower tail in the Gamma representation

This file proves the lower-tail estimate used in the universal permanent
theorem.  All constants are explicit.  In particular, under the convenient
eventual hypothesis `32s ≤ n`, the contribution is bounded by
`n s (255/256)^n`.
-/

open scoped BigOperators
open Set MeasureTheory

namespace LatinRectangles

/-- The Gamma-density contribution of the event `0 < T < n/2`. -/
noncomputable def gammaLowerTailExpectation (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∫ t : ℝ in Set.Ioo 0 ((n : ℝ) / 2),
      Real.exp (-t) * t ^ n * f t

/-- The matching integrand is integrable even at zero: after expansion,
every apparent inverse power cancels against the `t^n` in the density. -/
theorem gammaWeightedMatchingPartition_integrableOn {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * matchingPartition E t⁻¹)
      (Set.Ioi 0) := by
  classical
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
      matchingPartition E t⁻¹) =
      fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          Real.exp (-t) * t ^ n *
            ((t⁻¹) ^ S.card * (∏ i ∈ S, E (σ i) i) /
              ((n - S.card).factorial : ℝ)) := by
    funext t
    rw [matchingPartition, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [Finset.mul_sum]
  rw [hfun]
  apply integrable_finset_sum
  intro σ hσ
  apply integrable_finset_sum
  intro S hS
  have hcard : S.card ≤ n := by
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    simpa using hc
  let c : ℝ := (∏ i ∈ S, E (σ i) i) /
    ((n - S.card).factorial : ℝ)
  have hbase := gammaWeightedInversePow_integrableOn hcard
  have hmul := hbase.mul_const c
  refine hmul.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp only [c]
  ring

theorem gammaWeightedMatchingPartitionSubOneAbs_integrableOn {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
        |matchingPartition E t⁻¹ - 1|)
      (Set.Ioi 0) := by
  have hZ := gammaWeightedMatchingPartition_integrableOn E
  have hone := gammaWeightedInversePow_integrableOn (n := n) (r := 0)
    (Nat.zero_le n)
  have hdiff := hZ.sub hone
  have habs : IntegrableOn
      (fun t : ℝ ↦ ‖Real.exp (-t) * t ^ n * matchingPartition E t⁻¹ -
        Real.exp (-t) * t ^ n * (t⁻¹) ^ 0‖) (Set.Ioi 0) :=
    hdiff.norm
  refine habs.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  simp only [pow_zero, mul_one]
  rw [show Real.exp (-t) * t ^ n * matchingPartition E t⁻¹ -
      Real.exp (-t) * t ^ n =
      (Real.exp (-t) * t ^ n) * (matchingPartition E t⁻¹ - 1) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg ht.le n))]

/-- Pointwise cancellation of the inverse powers in the elementary
hard-core lower-tail bound. -/
theorem gammaMatchingTail_integrand_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (ht : 0 < t) :
    Real.exp (-t) * t ^ n * |matchingPartition E t⁻¹ - 1| ≤
      Real.exp (-t) * ((t + s) ^ n - t ^ n) := by
  have hZ := abs_matchingPartition_sub_one_le h hs t⁻¹
  rw [abs_inv, abs_of_pos ht] at hZ
  have ht0 := ht.ne'
  have hpow : t ^ n * ((1 + t⁻¹ * s) ^ n - 1) =
      (t + s) ^ n - t ^ n := by
    rw [mul_sub, mul_one, ← mul_pow]
    congr 1
    field_simp [ht0]
  have hnonneg : 0 ≤ Real.exp (-t) * t ^ n := by positivity
  calc
    Real.exp (-t) * t ^ n * |matchingPartition E t⁻¹ - 1| ≤
        Real.exp (-t) * t ^ n * ((1 + t⁻¹ * s) ^ n - 1) := by
      exact mul_le_mul_of_nonneg_left hZ hnonneg
    _ = Real.exp (-t) * ((t + s) ^ n - t ^ n) := by
      rw [show Real.exp (-t) * t ^ n *
          ((1 + t⁻¹ * s) ^ n - 1) =
          Real.exp (-t) *
            (t ^ n * ((1 + t⁻¹ * s) ^ n - 1)) by ring, hpow]

/-- Mean-value bound for the difference of two nonnegative powers. -/
theorem add_pow_sub_pow_le (n : ℕ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (t + s) ^ n - t ^ n ≤
      s * (n : ℝ) * (t + s) ^ (n - 1) := by
  have hnonneg : 0 ≤ (t + s) ^ n - t ^ n := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ ht (le_add_of_nonneg_right hs) n)
  have habs := abs_pow_sub_pow_le (a := t + s) (b := t) n
  rw [abs_of_nonneg hnonneg] at habs
  simpa [abs_of_nonneg hs, abs_of_nonneg ht,
    abs_of_nonneg (add_nonneg ht hs), max_eq_left (le_add_of_nonneg_right hs)]
    using habs

/-- The function controlling the lower-tail integrand. -/
noncomputable def gammaTailEnvelope (n : ℕ) (s t : ℝ) : ℝ :=
  Real.exp (-t) * (t + s) ^ (n - 1)

theorem hasDerivAt_gammaTailEnvelope {n : ℕ} (hn : 2 ≤ n)
    (s t : ℝ) :
    HasDerivAt (gammaTailEnvelope n s)
      (Real.exp (-t) * (t + s) ^ (n - 2) *
        ((n - 1 : ℕ) - (t + s))) t := by
  change HasDerivAt
    (fun x : ℝ ↦ Real.exp (-x) * (x + s) ^ (n - 1)) _ t
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x))
      (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1
    all_goals ring
  have hlin : HasDerivAt (fun x : ℝ ↦ x + s) 1 t := by
    simpa using (hasDerivAt_id t).add_const s
  have hpow := hlin.pow (n - 1)
  have hmul := hexp.mul hpow
  convert hmul using 1
  have hsub : n - 1 - 1 = n - 2 := by omega
  simp only [Pi.pow_apply]
  rw [hsub, Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  have hpred : n - 1 = n - 2 + 1 := by omega
  rw [hpred, pow_succ]
  ring

/-- The envelope is increasing as long as `t+s ≤ n-1`. -/
theorem gammaTailEnvelope_monotoneOn {n : ℕ} (hn : 2 ≤ n) {s a : ℝ}
    (hs : 0 ≤ s) (_ha : 0 ≤ a) (hendpoint : a + s ≤ n - 1) :
    MonotoneOn (gammaTailEnvelope n s) (Set.Icc 0 a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
  · unfold gammaTailEnvelope
    fun_prop
  · unfold gammaTailEnvelope
    fun_prop
  · intro t ht
    rw [(hasDerivAt_gammaTailEnvelope hn s t).deriv]
    have htI : t ∈ Set.Icc (0 : ℝ) a := interior_subset ht
    have hbase : 0 ≤ t + s := by linarith [htI.1]
    have htend : t + s ≤ (n : ℝ) - 1 := by linarith [htI.2]
    have hlast : 0 ≤ (n - 1 : ℕ) - (t + s) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      linarith
    positivity

/-- Integral form of the paper's monotonicity estimate. -/
theorem gammaLowerTailExpectation_abs_matching_sub_one_le_raw {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 2 ≤ n) (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hsmall : s ≤ (n : ℝ) / 2 - 1) :
    gammaLowerTailExpectation n
        (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
      ((n : ℝ) ^ 2 * s / (2 * (n.factorial : ℝ))) *
        Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2 + s) ^ (n - 1) := by
  let a : ℝ := (n : ℝ) / 2
  have ha : 0 ≤ a := by positivity
  have hend : a + s ≤ (n : ℝ) - 1 := by
    dsimp only [a]
    linarith
  have hmono := gammaTailEnvelope_monotoneOn hn hs ha hend
  have hZint := gammaWeightedMatchingPartitionSubOneAbs_integrableOn E
  have hZint' : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
        |matchingPartition E t⁻¹ - 1|) (Set.Ioo 0 a) :=
    hZint.mono_set Set.Ioo_subset_Ioi_self
  have henvcont : ContinuousOn (fun _t : ℝ ↦
      s * (n : ℝ) * gammaTailEnvelope n s a) (Set.Icc 0 a) :=
    continuousOn_const
  have henvint : IntegrableOn (fun _t : ℝ ↦
      s * (n : ℝ) * gammaTailEnvelope n s a) (Set.Ioo 0 a) :=
    henvcont.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self (by simp [Real.volume_Ioo])
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) a,
      Real.exp (-t) * t ^ n * |matchingPartition E t⁻¹ - 1| ≤
        s * (n : ℝ) * gammaTailEnvelope n s a := by
    intro t ht
    calc
      Real.exp (-t) * t ^ n * |matchingPartition E t⁻¹ - 1| ≤
          Real.exp (-t) * ((t + s) ^ n - t ^ n) :=
        gammaMatchingTail_integrand_le h hs ht.1
      _ ≤ Real.exp (-t) *
          (s * (n : ℝ) * (t + s) ^ (n - 1)) := by
        gcongr
        exact add_pow_sub_pow_le n ht.1.le hs
      _ = s * (n : ℝ) * gammaTailEnvelope n s t := by
        simp only [gammaTailEnvelope]
        ring
      _ ≤ s * (n : ℝ) * gammaTailEnvelope n s a := by
        gcongr
        exact hmono (Set.Ioo_subset_Icc_self ht)
          ⟨ha, le_rfl⟩ ht.2.le
  rw [gammaLowerTailExpectation]
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  calc
    (1 / (n.factorial : ℝ)) *
        ∫ t in Set.Ioo 0 a,
          Real.exp (-t) * t ^ n * |matchingPartition E t⁻¹ - 1| ≤
      (1 / (n.factorial : ℝ)) *
        ∫ _t in Set.Ioo 0 a,
          s * (n : ℝ) * gammaTailEnvelope n s a := by
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hZint' henvint measurableSet_Ioo hpoint) hfac
    _ = (1 / (n.factorial : ℝ)) *
        (a * (s * (n : ℝ) * gammaTailEnvelope n s a)) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal]
      · ring
      · simpa using ha
    _ = ((n : ℝ) ^ 2 * s / (2 * (n.factorial : ℝ))) *
        Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2 + s) ^ (n - 1) := by
      simp only [a, gammaTailEnvelope]
      ring

/-- A convenient elementary consequence of Stirling: `n! ≥ (n/3)^n`. -/
theorem div_three_pow_le_factorial (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.one_le_sqrt]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hprod : 0 ≤ 2 * Real.pi * (n : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by positivity)
    nlinarith [Real.pi_gt_three]
  have hbase : (n : ℝ) / 3 ≤ (n : ℝ) / Real.exp 1 := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) he0).2
    nlinarith [Real.exp_one_lt_three]
  calc
    ((n : ℝ) / 3) ^ n ≤ ((n : ℝ) / Real.exp 1) ^ n := by
      gcongr
    _ ≤ Real.sqrt (2 * Real.pi * n) *
        ((n : ℝ) / Real.exp 1) ^ n := by
      exact le_mul_of_one_le_left (by positivity) hsqrt
    _ ≤ (n.factorial : ℝ) := Stirling.le_factorial_stirling n

theorem exp_neg_half_le : Real.exp (-(1 : ℝ) / 2) ≤ 5 / 8 := by
  have hxpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hx : (8 / 5 : ℝ) < Real.exp ((1 : ℝ) / 2) := by
    nlinarith [Real.exp_one_gt_d9]
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hxpos]
  nlinarith

/-- The mass of the lower event for the explicit Gamma density. -/
noncomputable def gammaLowerTailMass (n : ℕ) : ℝ :=
  gammaLowerTailExpectation n (fun _ ↦ 1)

theorem gammaLowerTailMass_le_raw {n : ℕ} (hn : 1 ≤ n) :
    gammaLowerTailMass n ≤
      ((n : ℝ) / (2 * (n.factorial : ℝ))) *
        Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2) ^ n := by
  let a : ℝ := (n : ℝ) / 2
  have ha : 0 ≤ a := by positivity
  have hmono := gammaTailEnvelope_monotoneOn (n := n + 1)
    (by omega : 2 ≤ n + 1) (s := 0) (a := a) (by norm_num) ha (by
      dsimp only [a]
      push_cast
      linarith)
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n) (Set.Ioo 0 a) := by
    have h := gammaWeightedInversePow_integrableOn (n := n) (r := 0)
      (Nat.zero_le n)
    refine (h.mono_set Set.Ioo_subset_Ioi_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp
  have hconst : IntegrableOn (fun _t : ℝ ↦
      Real.exp (-a) * a ^ n) (Set.Ioo 0 a) := by
    exact continuousOn_const.integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self (by simp [Real.volume_Ioo])
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) a,
      Real.exp (-t) * t ^ n ≤ Real.exp (-a) * a ^ n := by
    intro t ht
    have hle := hmono (Set.Ioo_subset_Icc_self ht) ⟨ha, le_rfl⟩ ht.2.le
    simpa [gammaTailEnvelope] using hle
  rw [gammaLowerTailMass, gammaLowerTailExpectation]
  simp only [mul_one]
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  calc
    (1 / (n.factorial : ℝ)) *
        ∫ t in Set.Ioo 0 a, Real.exp (-t) * t ^ n ≤
      (1 / (n.factorial : ℝ)) *
        ∫ _t in Set.Ioo 0 a, Real.exp (-a) * a ^ n := by
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hbase hconst measurableSet_Ioo hpoint) hfac
    _ = (1 / (n.factorial : ℝ)) *
        (a * (Real.exp (-a) * a ^ n)) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal]
      · ring
      · simpa using ha
    _ = ((n : ℝ) / (2 * (n.factorial : ℝ))) *
        Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2) ^ n := by
      simp only [a]
      ring

/-- An explicit exponentially small bound for the lower Gamma event. -/
theorem gammaLowerTailMass_le {n : ℕ} (hn : 1 ≤ n) :
    gammaLowerTailMass n ≤
      ((n : ℝ) / 2) * (15 / 16 : ℝ) ^ n := by
  have hraw := gammaLowerTailMass_le_raw hn
  have hfac := div_three_pow_le_factorial n hn
  have hfacInv : (1 / (n.factorial : ℝ)) ≤
      1 / (((n : ℝ) / 3) ^ n) := by
    gcongr
  have hexppow : Real.exp (-(n : ℝ) / 2) ≤ (5 / 8 : ℝ) ^ n := by
    have hexpeq : Real.exp (-(n : ℝ) / 2) =
        Real.exp (-(1 : ℝ) / 2) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexpeq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_half_le n
  calc
    gammaLowerTailMass n ≤
        ((n : ℝ) / (2 * (n.factorial : ℝ))) *
          Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2) ^ n := hraw
    _ ≤ ((n : ℝ) / 2) * (1 / (((n : ℝ) / 3) ^ n)) *
          ((5 / 8 : ℝ) ^ n) * ((n : ℝ) / 2) ^ n := by
      rw [show (n : ℝ) / (2 * (n.factorial : ℝ)) =
          ((n : ℝ) / 2) * (1 / (n.factorial : ℝ)) by ring]
      gcongr
    _ = ((n : ℝ) / 2) * (15 / 16 : ℝ) ^ n := by
      have hnNat : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnNat
      field_simp [hn0]
      rw [← mul_pow, ← mul_pow]
      congr 1
      all_goals ring

/-- Explicit geometric lower-tail estimate.  It is linear in `s`, as
required when `s` may tend to zero. -/
theorem gammaLowerTailExpectation_abs_matching_sub_one_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 3 ≤ n) (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hsmall : 32 * s ≤ n) :
    gammaLowerTailExpectation n
        (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
      (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by
  have hsmall' : s ≤ (n : ℝ) / 2 - 1 := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsle : s ≤ (n : ℝ) / 32 := by linarith
    linarith
  have hraw := gammaLowerTailExpectation_abs_matching_sub_one_le_raw
    (le_trans (by omega : 2 ≤ 3) hn) h hs hsmall'
  have hfac := div_three_pow_le_factorial n (by omega)
  have hfacpos : 0 < ((n : ℝ) / 3) ^ n := by positivity
  have hfacInv : (1 / (n.factorial : ℝ)) ≤
      1 / (((n : ℝ) / 3) ^ n) := by
    gcongr
  have hendpoint : (n : ℝ) / 2 + s ≤ 17 * (n : ℝ) / 32 := by
    have hsle : s ≤ (n : ℝ) / 32 := by
      linarith
    linarith
  have hnpow : 0 ≤ (n : ℝ) ^ 2 * s / 2 := by positivity
  have hexppow : Real.exp (-(n : ℝ) / 2) ≤ (5 / 8 : ℝ) ^ n := by
    have hexpeq : Real.exp (-(n : ℝ) / 2) =
        Real.exp (-(1 : ℝ) / 2) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexpeq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_half_le n
  calc
    gammaLowerTailExpectation n
        (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
      ((n : ℝ) ^ 2 * s / (2 * (n.factorial : ℝ))) *
        Real.exp (-(n : ℝ) / 2) * ((n : ℝ) / 2 + s) ^ (n - 1) := hraw
    _ ≤ ((n : ℝ) ^ 2 * s / 2) *
        (1 / (((n : ℝ) / 3) ^ n)) *
          ((5 / 8 : ℝ) ^ n) *
            ((17 * (n : ℝ) / 32) ^ (n - 1)) := by
      have hend0 : 0 ≤ (n : ℝ) / 2 + s := by positivity
      rw [show (n : ℝ) ^ 2 * s / (2 * (n.factorial : ℝ)) =
          ((n : ℝ) ^ 2 * s / 2) * (1 / (n.factorial : ℝ)) by ring]
      gcongr
    _ = (16 / 17 : ℝ) * (n : ℝ) * s *
        (255 / 256 : ℝ) ^ n := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h17 : (17 : ℝ) ≠ 0 := by norm_num
      rw [pow_sub₀ _ (by positivity : (17 * (n : ℝ) / 32 : ℝ) ≠ 0)
        (by omega : 1 ≤ n)]
      simp only [div_pow, mul_pow]
      field_simp [hn0, h17]
      have h255 : (3 : ℝ) ^ n * 5 ^ n * 17 ^ n = 255 ^ n := by
        rw [← mul_pow, ← mul_pow]
        norm_num
      have h256 : (8 : ℝ) ^ n * 32 ^ n = 256 ^ n := by
        rw [← mul_pow]
        norm_num
      rw [show s * (3 : ℝ) ^ n * 5 ^ n * 17 ^ n * 32 * 256 ^ n =
          s * ((3 : ℝ) ^ n * 5 ^ n * 17 ^ n) * 32 * 256 ^ n by ring,
        h255,
        show s * 2 * (8 : ℝ) ^ n * 32 ^ n * 16 * 255 ^ n =
          s * 2 * ((8 : ℝ) ^ n * 32 ^ n) * 16 * 255 ^ n by ring,
        h256]
      ring
    _ ≤ (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by
      have hnonneg : 0 ≤ (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by positivity
      nlinarith

end LatinRectangles
