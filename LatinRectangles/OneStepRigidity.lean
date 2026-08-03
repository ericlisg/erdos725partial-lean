import LatinRectangles.PermanentApproximation
import LatinRectangles.Extension
import LatinRectangles.Normalization

/-!
# Pointwise residual permanent and one-row rigidity

This file connects the universal permanent theorem to the normalized Gram
matrix of a residual Latin-rectangle graph.  It also records the exact
decomposition of the pointwise extension logarithm into the determinant
remainder and the permanent-approximation error.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- At scale `t=n`, the Gram matrix of the residual deviation is exactly
the normalized centred Gram matrix used in the one-row argument. -/
theorem scaledPermanentGram_residualDeviation_eq_normalizedGram
    {k n : ℕ} (hkn : k < n) (R : LatinRectangle k n) :
    scaledPermanentGram (residualDeviation R) n = normalizedGram R := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn).ne'
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
  ext i j
  simp only [scaledPermanentGram, permanentGram, residualDeviation,
    normalizedGram, centeredGram, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.transpose_smul]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  field_simp [hn, hd]

/-- The generic determinant potential specializes to the determinant
potential of the normalized residual Gram matrix. -/
theorem permanentEigenPotential_residualDeviation_eq_determinantPotential
    {k n : ℕ} (hkn : k < n) (hhalf : 2 * k ≤ n)
    (R : LatinRectangle k n)
    (hsmall : ((2 * k : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 < 1) :
    permanentEigenPotential (residualDeviation R) n =
      determinantPotential R := by
  have hnNat : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hE := residualDeviation_smallLineNormConditions hnNat hhalf R
  have hspec := permanentDeterminantPotential_eq_gramEigenvalue_sum
    hE (show (0 : ℝ) ≤ 2 * k by positivity)
    (show (0 : ℝ) < n by exact_mod_cast hnNat) (by simpa using hsmall)
  rw [← hspec]
  unfold permanentDeterminantPotential determinantPotential
  rw [scaledPermanentGram_residualDeviation_eq_normalizedGram hkn R]

/-- The determinant potential is its exact trace term plus the nonlinear
remainder. -/
theorem determinantPotential_eq_trace_half_add_remainder
    {k n : ℕ} (R : LatinRectangle k n) :
    determinantPotential R =
      (1 / 2 : ℝ) * Matrix.trace (normalizedGram R) +
        determinantRemainder R := by
  unfold determinantRemainder
  ring

/-- For a residual graph the trace term is exactly `k/(2(n-k))`. -/
theorem determinantPotential_eq_oneRowExponent_add_remainder
    {k n : ℕ} (hkn : k < n) (R : LatinRectangle k n) :
    determinantPotential R =
      (k : ℝ) / (2 * (n - k : ℕ)) + determinantRemainder R := by
  rw [determinantPotential_eq_trace_half_add_remainder,
    trace_normalizedGram hkn]
  ring

/-- The pointwise extension count divided by the paper's one-row factor. -/
noncomputable def pointwiseNormalizedExtension {k n : ℕ}
    (R : LatinRectangle k n) : ℝ :=
  (extensionCount R : ℝ) / oneRowFactor k n

/-- After the exact residual scaling is cancelled, the pointwise normalized
extension is just the normalized residual permanent divided by the linear
trace exponential. -/
theorem pointwiseNormalizedExtension_eq_residualPermanent {k n : ℕ}
    (hkn : k < n) (R : LatinRectangle k n) :
    pointwiseNormalizedExtension R =
      (Matrix.permanent (allOnesMatrix n + residualDeviation R) /
        (n.factorial : ℝ)) /
          Real.exp ((k : ℝ) / (2 * (n - k : ℕ))) := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn).ne'
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hbase : 1 - (k : ℝ) / n =
      ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hkn.le]
    field_simp [hn]
  unfold pointwiseNormalizedExtension oneRowFactor
  rw [extensionCount_scaled_permanent hkn R, hbase]
  field_simp [hn, hd, hfac, Real.exp_ne_zero]

/-- Exact pointwise decomposition: normalized extension equals the
exponential of the nonlinear determinant remainder plus the normalized
permanent error. -/
theorem pointwiseNormalizedExtension_sub_exp_remainder {k n : ℕ}
    (hkn : k < n) (R : LatinRectangle k n) :
    pointwiseNormalizedExtension R - Real.exp (determinantRemainder R) =
      (Matrix.permanent (allOnesMatrix n + residualDeviation R) /
          (n.factorial : ℝ) -
        Real.exp (determinantPotential R)) /
          Real.exp ((k : ℝ) / (2 * (n - k : ℕ))) := by
  rw [pointwiseNormalizedExtension_eq_residualPermanent hkn R,
    determinantPotential_eq_oneRowExponent_add_remainder hkn R,
    Real.exp_add]
  field_simp [Real.exp_ne_zero]

/-- The universal permanent estimate specialized to one residual graph.
All constants remain explicit; the only analytic input is the fixed-scale
matching approximation. -/
theorem residualPermanent_additive_approximation_of_fixedT
    {k n : ℕ} (hn : 256 ≤ n) (hline : 64 * k ≤ n)
    (R : LatinRectangle k n) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : FixedTMatchingApproximation (residualDeviation R)
      (2 * k) Cfix) :
    |Matrix.permanent (allOnesMatrix n + residualDeviation R) /
        (n.factorial : ℝ) - Real.exp (determinantPotential R)| ≤
      Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n := by
  have hn0 : 0 < n := by omega
  have hkn : k < n := by omega
  have hhalf : 2 * k ≤ n := by omega
  have hE := residualDeviation_smallLineNormConditions hn0 hhalf R
  have hsmall : 32 * (2 * (k : ℝ)) ≤ (n : ℝ) := by
    have hh : 64 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hline
    nlinarith
  have hexpsmall : 4 * (1 : ℝ) * (2 * k) ≤ (n : ℝ) := by
    have hh : 8 * (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 8 * k ≤ n by omega)
    nlinarith
  have hp := permanent_additive_approximation_of_fixedT hn hE
    (show (0 : ℝ) ≤ 2 * k by positivity) (by norm_num) hCfix
    hsmall hexpsmall hfix
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2klt : (2 * (k : ℝ)) < (n : ℝ) := by
    exact_mod_cast (show 2 * k < n by omega)
  have hgramsmall : ((2 * k : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hnR)]
    norm_num at h2klt ⊢
    nlinarith
  rw [permanentEigenPotential_residualDeviation_eq_determinantPotential
    hkn hhalf R hgramsmall] at hp
  convert hp using 1
  all_goals ring

/-- Dividing by the nonnegative trace exponential cannot enlarge the
residual permanent error. -/
theorem pointwiseNormalizedExtension_sub_exp_remainder_le
    {k n : ℕ} (hn : 256 ≤ n) (hline : 64 * k ≤ n)
    (R : LatinRectangle k n) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : FixedTMatchingApproximation (residualDeviation R)
      (2 * k) Cfix) :
    |pointwiseNormalizedExtension R - Real.exp (determinantRemainder R)| ≤
      Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n := by
  have hkn : k < n := by omega
  have hp := residualPermanent_additive_approximation_of_fixedT
    hn hline R hCfix hfix
  rw [pointwiseNormalizedExtension_sub_exp_remainder hkn R,
    abs_div, abs_of_pos (Real.exp_pos _)]
  have hexpOne : 1 ≤ Real.exp ((k : ℝ) / (2 * (n - k : ℕ))) := by
    rw [Real.one_le_exp_iff]
    positivity
  exact (div_le_self (abs_nonneg _) hexpOne).trans hp

/-- Pointwise triangle inequality separating the permanent error from the
nonlinear determinant remainder. -/
theorem pointwiseNormalizedExtension_sub_one_le
    {k n : ℕ} (R : LatinRectangle k n) :
    |pointwiseNormalizedExtension R - 1| ≤
      |pointwiseNormalizedExtension R - Real.exp (determinantRemainder R)| +
        |Real.exp (determinantRemainder R) - 1| := by
  rw [show pointwiseNormalizedExtension R - 1 =
      (pointwiseNormalizedExtension R - Real.exp (determinantRemainder R)) +
        (Real.exp (determinantRemainder R) - 1) by ring]
  exact abs_add_le _ _

/-- The relative extension ratio is controlled by the uniform average of
the pointwise relative errors. -/
theorem extension_ratio_relative_error_le_average_abs {k n : ℕ}
    (hkn : k < n) :
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      rectangleAverage (fun R : LatinRectangle k n ↦
        |pointwiseNormalizedExtension R - 1|) := by
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (0 : ℝ) < rectangleCount k n := by
    exact_mod_cast hcountNat
  have hB := oneRowFactor_pos hkn
  have havg : ((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
      oneRowFactor k n =
      rectangleAverage (fun R : LatinRectangle k n ↦
        pointwiseNormalizedExtension R) := by
    rw [rectangleCount_succ_ratio k n hkn.le]
    unfold rectangleAverage pointwiseNormalizedExtension
    have hsum : (∑ R : LatinRectangle k n,
        (extensionCount R : ℝ) / oneRowFactor k n) =
        (∑ R : LatinRectangle k n, (extensionCount R : ℝ)) /
          oneRowFactor k n := by
      rw [Finset.sum_div]
    rw [hsum]
    ring
  rw [havg]
  have hone := rectangleAverage_const hkn.le 1
  conv_lhs => rw [← hone]
  unfold rectangleAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcount]
  exact div_le_div_of_nonneg_right
    (Finset.abs_sum_le_sum_abs _ _) hcount.le

/-- Monotonicity of the uniform finite rectangle average. -/
theorem rectangleAverage_mono {k n : ℕ} (hkn : k ≤ n)
    {f g : LatinRectangle k n → ℝ} (hfg : ∀ R, f R ≤ g R) :
    rectangleAverage f ≤ rectangleAverage g := by
  have hcount : (0 : ℝ) < rectangleCount k n := by
    exact_mod_cast rectangleCount_pos_of_le hkn
  unfold rectangleAverage
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun R _ ↦ hfg R) hcount.le

theorem rectangleAverage_add {k n : ℕ} (f g : LatinRectangle k n → ℝ) :
    rectangleAverage (fun R ↦ f R + g R) =
      rectangleAverage f + rectangleAverage g := by
  unfold rectangleAverage
  rw [Finset.sum_add_distrib]
  ring

theorem rectangleAverage_const_add {k n : ℕ} (hkn : k ≤ n)
    (c : ℝ) (f : LatinRectangle k n → ℝ) :
    rectangleAverage (fun R ↦ c + f R) = c + rectangleAverage f := by
  rw [rectangleAverage_add, rectangleAverage_const hkn]

/-- In the paper's very small residual regime the nonlinear determinant
remainder is uniformly at most one, so the elementary exponential bound is
available pointwise. -/
theorem determinantRemainder_le_one_of_64_mul_le {k n : ℕ}
    (hn : 256 ≤ n) (hline : 64 * k ≤ n) (R : LatinRectangle k n) :
    determinantRemainder R ≤ 1 := by
  have hkn : k < n := by omega
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast hdNat
  let x : ℝ := (k : ℝ) / (n - k : ℕ)
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    positivity
  have htwo : 2 * k ≤ n - k := by omega
  have htwoR : 2 * (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast htwo
  have hxhalf : x ≤ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [div_le_iff₀ hd]
    nlinarith
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg x]
  have hxsmall : x ^ 2 < 1 := hx2.trans_lt (by norm_num)
  have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
    simpa only [x, div_pow] using hxsmall
  have hpoint := determinantRemainder_pointwise_le hkn R hsmall
  have hx3 : x ^ 2 * x ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) :=
    mul_le_mul hx2 hxhalf hx0 (by norm_num)
  have hden : 0 < 4 * (1 - x ^ 2) := by nlinarith
  have hratio : x ^ 2 * x / (4 * (1 - x ^ 2)) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith
  calc
    determinantRemainder R ≤
        x ^ 2 * x / (4 * (1 - x ^ 2)) := by
      simpa only [x, div_pow] using hpoint
    _ ≤ 1 := hratio

/-- On the same range, exponentiating the determinant remainder loses only
the explicit factor two. -/
theorem abs_exp_determinantRemainder_sub_one_le {k n : ℕ}
    (hn : 256 ≤ n) (hline : 64 * k ≤ n) (R : LatinRectangle k n) :
    |Real.exp (determinantRemainder R) - 1| ≤
      2 * determinantRemainder R := by
  have hkn : k < n := by omega
  have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
    have hd : (0 : ℝ) < (n - k : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hkn
    have hklt : (k : ℝ) < (n - k : ℕ) := by
      exact_mod_cast (show k < n - k by omega)
    rw [div_lt_one (sq_pos_of_pos hd)]
    nlinarith
  have hU0 := (determinantRemainder_nonneg_and_le hkn R hsmall).1
  have hU1 := determinantRemainder_le_one_of_64_mul_le hn hline R
  have habs : |determinantRemainder R| ≤ 1 := by
    rw [abs_of_nonneg hU0]
    exact hU1
  have hexp := Real.abs_exp_sub_one_le habs
  simpa only [abs_of_nonneg hU0] using hexp

/-- Uniform residual fixed-scale hypothesis, isolated so that the analytic
cluster theorem can discharge it once and for all. -/
def UniformResidualFixedTMatchingApproximation (k n : ℕ) (Cfix : ℝ) : Prop :=
  ∀ R : LatinRectangle k n,
    FixedTMatchingApproximation (residualDeviation R) (2 * k) Cfix

/-- Explicit averaged pointwise extension bound, conditional only on the
uniform residual fixed-scale estimate. -/
theorem average_pointwiseNormalizedExtension_sub_one_le {k n : ℕ}
    (hn : 256 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    rectangleAverage (fun R : LatinRectangle k n ↦
        |pointwiseNormalizedExtension R - 1|) ≤
      (Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
        2 * rectangleAverage (fun R : LatinRectangle k n ↦
          determinantRemainder R) := by
  have hkn : k < n := by omega
  let err : ℝ := Cfix * (2 * k) / (n : ℝ) ^ 2 +
    8000 * (2 * k) / (n : ℝ) ^ 2 +
      (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n
  calc
    rectangleAverage (fun R : LatinRectangle k n ↦
        |pointwiseNormalizedExtension R - 1|) ≤
      rectangleAverage (fun R : LatinRectangle k n ↦
        err + 2 * determinantRemainder R) := by
      apply rectangleAverage_mono hkn.le
      intro R
      calc
        |pointwiseNormalizedExtension R - 1| ≤
            |pointwiseNormalizedExtension R -
              Real.exp (determinantRemainder R)| +
              |Real.exp (determinantRemainder R) - 1| :=
          pointwiseNormalizedExtension_sub_one_le R
        _ ≤ err + 2 * determinantRemainder R :=
          add_le_add
            (pointwiseNormalizedExtension_sub_exp_remainder_le
              hn hline R hCfix (hfix R))
            (abs_exp_determinantRemainder_sub_one_le hn hline R)
    _ = err + 2 * rectangleAverage (fun R : LatinRectangle k n ↦
          determinantRemainder R) := by
      rw [rectangleAverage_const_add hkn.le]
      unfold rectangleAverage
      rw [← Finset.mul_sum]
      ring
    _ = _ := rfl

theorem one_step_relative_error_le_of_fixedT {k n : ℕ}
    (hn : 256 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      (Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
        2 * rectangleAverage (fun R : LatinRectangle k n ↦
          determinantRemainder R) := by
  have hkn : k < n := by omega
  exact (extension_ratio_relative_error_le_average_abs hkn).trans
    (average_pointwiseNormalizedExtension_sub_one_le hn hline hCfix hfix)

/-- The same one-step estimate with the exact fourth-moment bound inserted,
so no expectation remains on the right-hand side. -/
theorem one_step_relative_error_le_of_fixedT_explicit {k n : ℕ}
    (hk : 1 ≤ k) (hn : 256 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      (Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
        2 *
          (((((n : ℝ) * k * (k - 1) * (n - k) +
              (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
            (((n - k : ℕ) : ℝ) ^ 4 *
              (4 * (1 - (k : ℝ) ^ 2 /
                ((n - k : ℕ) : ℝ) ^ 2))))) := by
  have hkn : k < n := by omega
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hklt : (k : ℝ) < (n - k : ℕ) := by
    exact_mod_cast (show k < n - k by omega)
  have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hd)]
    nlinarith
  have hbase := one_step_relative_error_le_of_fixedT hn hline hCfix hfix
  have hU := average_determinantRemainder_le hk hkn hsmall
  refine hbase.trans ?_
  gcongr

/-- A deliberately coarse polynomial majorant for the geometric Gamma-tail
factor.  Its large constant keeps the proof elementary and is harmless for
the asymptotic theorem. -/
theorem two_fifty_five_over_two_fifty_six_pow_le_inv_cube {n : ℕ}
    (hn : 1024 ≤ n) :
    (255 / 256 : ℝ) ^ n ≤ (1024 : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
      have hpow : (255 / 256 : ℝ) ^ 1024 ≤ 1 := by
        exact pow_le_one₀ (by norm_num) (by norm_num)
      convert hpow using 1
      all_goals norm_num
  | succ n hn ih =>
      have hnR : (1024 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by positivity
      have hs0 : (0 : ℝ) < n + 1 := by positivity
      rw [pow_succ]
      calc
        (255 / 256 : ℝ) ^ n * (255 / 256 : ℝ) ≤
            ((1024 : ℝ) ^ 3 / (n : ℝ) ^ 3) * (255 / 256 : ℝ) := by
          exact mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ (1024 : ℝ) ^ 3 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
          have hcube : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1024) :=
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hnR)
          have hsquare : 0 ≤ (n : ℝ) * ((n : ℝ) - 1024) :=
            mul_nonneg hn0.le (sub_nonneg.mpr hnR)
          field_simp [hn0.ne', hs0.ne']
          push_cast
          nlinarith

theorem gamma_geometric_error_le_inv_sq {n k : ℕ} (hn : 1024 ≤ n) :
    (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n ≤
      (2 * (1024 : ℝ) ^ 3) * (k : ℝ) / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgeom := two_fifty_five_over_two_fifty_six_pow_le_inv_cube hn
  calc
    (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n ≤
        (n : ℝ) * (2 * k) * ((1024 : ℝ) ^ 3 / (n : ℝ) ^ 3) := by
      gcongr
    _ = (2 * (1024 : ℝ) ^ 3) * (k : ℝ) / (n : ℝ) ^ 2 := by
      field_simp [hn0.ne']

/-- Elementary simplification of the exact fourth-moment rational function
in the sparse-line range. -/
theorem two_mul_determinant_remainder_rational_le
    {N K : ℝ} (hK : 1 ≤ K) (hN : 256 ≤ N) (hline : 64 * K ≤ N) :
    2 *
        (((N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2) /
            (N - 1)) /
          ((N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2)))) ≤
      K / N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hD0 : 0 < N - K := by linarith
  have hDhalf : N / 2 ≤ N - K := by linarith
  have hdiffhalf : N ^ 2 / 2 ≤ (N - K) ^ 2 - K ^ 2 := by
    have hmul : N * (N / 2) ≤ N * (N - 2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    nlinarith
  have hDsq : N ^ 2 / 4 ≤ (N - K) ^ 2 := by
    nlinarith [sq_nonneg ((N - K) - N / 2)]
  let Q : ℝ := (N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2))
  have hQeq : Q = 4 * (N - K) ^ 2 * ((N - K) ^ 2 - K ^ 2) := by
    dsimp [Q]
    field_simp [hD0.ne']
  have hQ : N ^ 4 / 2 ≤ Q := by
    have hmul := mul_le_mul hDsq hdiffhalf
      (by positivity : 0 ≤ N ^ 2 / 2) (sq_nonneg (N - K))
    rw [hQeq]
    nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < N ^ 4 / 2) hQ
  let A : ℝ := N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2
  have hAone : N * K * (K - 1) * (N - K) ≤ N ^ 2 * K ^ 2 := by
    calc
      N * K * (K - 1) * (N - K) ≤ N * K * K * N := by gcongr <;> linarith
      _ = N ^ 2 * K ^ 2 := by ring
  have hAtwo : K ^ 2 * (N - K) ^ 2 ≤ N ^ 2 * K ^ 2 := by
    have hDle : N - K ≤ N := by linarith
    have hsq : (N - K) ^ 2 ≤ N ^ 2 := by nlinarith
    calc
      K ^ 2 * (N - K) ^ 2 ≤ K ^ 2 * N ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg K)
      _ = N ^ 2 * K ^ 2 := by ring
  have hA : A ≤ 2 * N ^ 2 * K ^ 2 := by
    dsimp [A]
    linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hNumerator : A / (N - 1) ≤ 4 * N * K ^ 2 := by
    apply (div_le_iff₀ hNm1).2
    calc
      A ≤ 2 * N ^ 2 * K ^ 2 := hA
      _ ≤ (4 * N * K ^ 2) * (N - 1) := by
        have hm := mul_le_mul_of_nonneg_left
          (show N / 2 ≤ N - 1 by linarith)
          (show 0 ≤ 4 * N * K ^ 2 by positivity)
        nlinarith
  have hFraction : A / (N - 1) / Q ≤ 8 * K ^ 2 / N ^ 3 := by
    apply (div_le_iff₀ hQ0).2
    calc
      A / (N - 1) ≤ 4 * N * K ^ 2 := hNumerator
      _ = (8 * K ^ 2 / N ^ 3) * (N ^ 4 / 2) := by
        field_simp [hN0.ne']
        norm_num
      _ ≤ (8 * K ^ 2 / N ^ 3) * Q := by
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
  rw [show
    (N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2)) = Q by rfl,
    show N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2 = A by rfl]
  calc
    2 * (A / (N - 1) / Q) ≤ 2 * (8 * K ^ 2 / N ^ 3) := by gcongr
    _ = 16 * K ^ 2 / N ^ 3 := by ring
    _ ≤ K / N ^ 2 := by
      apply (div_le_iff₀ (pow_pos hN0 3)).2
      field_simp [hN0.ne']
      linarith

theorem two_mul_determinant_remainder_explicit_le {n k : ℕ}
    (hk : 1 ≤ k) (hn : 256 ≤ n) (hline : 64 * k ≤ n) :
    2 *
        (((((n : ℝ) * k * (k - 1) * (n - k) +
            (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
          (((n - k : ℕ) : ℝ) ^ 4 *
            (4 * (1 - (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2))))) ≤
      (k : ℝ) / (n : ℝ) ^ 2 := by
  have hkn : k ≤ n := by omega
  have hreal := two_mul_determinant_remainder_rational_le
    (N := (n : ℝ)) (K := (k : ℝ))
    (by exact_mod_cast hk) (by exact_mod_cast hn) (by exact_mod_cast hline)
  simpa [Nat.cast_sub hkn] using hreal

/-- A clean `C k/n²` one-row estimate, conditional only on the fixed-scale
matching theorem.  All Gamma-tail and fourth-moment terms have been absorbed
into one absolute numerical constant. -/
theorem one_step_relative_error_le_of_fixedT_polynomial {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1024 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      (2 * Cfix + 16000 + 2 * (1024 : ℝ) ^ 3 + 1) *
        (k : ℝ) / (n : ℝ) ^ 2 := by
  have hbase := one_step_relative_error_le_of_fixedT_explicit
    hk (by omega : 256 ≤ n) hline hCfix hfix
  have htail := gamma_geometric_error_le_inv_sq (k := k) hn
  have hrem := two_mul_determinant_remainder_explicit_le
    hk (by omega : 256 ≤ n) hline
  calc
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      (Cfix * (2 * k) / (n : ℝ) ^ 2 +
        8000 * (2 * k) / (n : ℝ) ^ 2 +
          (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
        2 *
          (((((n : ℝ) * k * (k - 1) * (n - k) +
              (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
            (((n - k : ℕ) : ℝ) ^ 4 *
              (4 * (1 - (k : ℝ) ^ 2 /
                ((n - k : ℕ) : ℝ) ^ 2))))) := hbase
    _ = (2 * Cfix + 16000) * ((k : ℝ) / (n : ℝ) ^ 2) +
        ((n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
        2 *
          (((((n : ℝ) * k * (k - 1) * (n - k) +
              (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
            (((n - k : ℕ) : ℝ) ^ 4 *
              (4 * (1 - (k : ℝ) ^ 2 /
                ((n - k : ℕ) : ℝ) ^ 2))))) := by ring
    _ ≤ (2 * Cfix + 16000) * ((k : ℝ) / (n : ℝ) ^ 2) +
        (2 * (1024 : ℝ) ^ 3) * (k : ℝ) / (n : ℝ) ^ 2 +
        (k : ℝ) / (n : ℝ) ^ 2 := by
      gcongr
    _ = (2 * Cfix + 16000 + 2 * (1024 : ℝ) ^ 3 + 1) *
        (k : ℝ) / (n : ℝ) ^ 2 := by ring

@[simp] theorem one_step_relative_error_zero (n : ℕ) :
    |((rectangleCount 1 n : ℝ) / rectangleCount 0 n) /
        oneRowFactor 0 n - 1| = 0 := by
  have hfac : (((n.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  simp [rectangleCount_zero, rectangleCount_one, oneRowFactor, hfac]

theorem one_step_relative_error_le_of_fixedT_polynomial_all {k n : ℕ}
    (hn : 1024 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    |((rectangleCount (k + 1) n : ℝ) / rectangleCount k n) /
        oneRowFactor k n - 1| ≤
      (2 * Cfix + 16000 + 2 * (1024 : ℝ) ^ 3 + 1) *
        (k : ℝ) / (n : ℝ) ^ 2 := by
  by_cases hk0 : k = 0
  · subst k
    simp
  · exact one_step_relative_error_le_of_fixedT_polynomial
      (Nat.one_le_iff_ne_zero.mpr hk0) hn hline hCfix hfix

end LatinRectangles
