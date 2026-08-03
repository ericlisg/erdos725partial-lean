import LatinRectangles.GammaAverage

/-!
# From a fixed-scale matching estimate to the permanent theorem

This file closes the analytic part of the universal permanent argument.  Its
only remaining input is the fixed-`t` matching approximation supplied by the
cluster expansion.  The Gamma representation, lower tail, centering at `n`,
and exponential averaging are all discharged here with explicit constants.
-/

open Set MeasureTheory

namespace LatinRectangles

/-- The exact pointwise output required from the fixed-`t` cluster argument.
It is deliberately phrased after exponentiation, which is the form consumed
by the Gamma representation. -/
def FixedTMatchingApproximation {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (s Cfix : ℝ) : Prop :=
  ∀ t : ℝ, (n : ℝ) / 2 ≤ t →
    |matchingPartition E t⁻¹ - Real.exp (permanentEigenPotential E t)| ≤
      Cfix * s / (n : ℝ) ^ 2

/-- The logarithmic form actually produced by the connected cluster
expansion. -/
def FixedTLogApproximation {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (s Cfix : ℝ) : Prop :=
  ∀ t : ℝ, (n : ℝ) / 2 ≤ t →
    0 < matchingPartition E t⁻¹ ∧
      |Real.log (matchingPartition E t⁻¹) - permanentEigenPotential E t| ≤
        Cfix * s / (n : ℝ) ^ 2

/-- A small logarithmic fixed-`t` error gives the exponentiated form, with
only the explicit factor six lost. -/
theorem fixedTMatchingApproximation_of_log {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ Cfix : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (_hCfix : 0 ≤ Cfix)
    (hsmall : 4 * s ≤ n) (hexpsmall : 4 * C₀ * s ≤ n)
    (herror : Cfix * s / (n : ℝ) ^ 2 ≤ 1)
    (hlog : FixedTLogApproximation E s Cfix) :
    FixedTMatchingApproximation E s (6 * Cfix) := by
  intro t ht
  let eps : ℝ := Real.log (matchingPartition E t⁻¹) -
    permanentEigenPotential E t
  have hZ := hlog t ht
  have heps : |eps| ≤ Cfix * s / (n : ℝ) ^ 2 := hZ.2
  have heps1 : |eps| ≤ 1 := heps.trans herror
  have hD := permanentEigenPotential_upperEvent_bounds hn h hs hC₀ hsmall ht
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hDone : permanentEigenPotential E t ≤ 1 := by
    apply hD.2.trans
    apply (div_le_iff₀ hnR).2
    simpa using hexpsmall
  have hDexp : Real.exp (permanentEigenPotential E t) ≤ 3 :=
    (Real.exp_le_exp.mpr hDone).trans Real.exp_one_lt_three.le
  have hidentity : matchingPartition E t⁻¹ -
      Real.exp (permanentEigenPotential E t) =
      Real.exp (permanentEigenPotential E t) * (Real.exp eps - 1) := by
    have hlogexp := Real.exp_log hZ.1
    rw [← hlogexp]
    simp only [eps]
    rw [show Real.log (matchingPartition E t⁻¹) =
        permanentEigenPotential E t +
          (Real.log (matchingPartition E t⁻¹) -
            permanentEigenPotential E t) by ring,
      Real.exp_add]
    ring
  rw [hidentity, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (permanentEigenPotential E t) * |Real.exp eps - 1| ≤
        Real.exp (permanentEigenPotential E t) * (2 * |eps|) := by
      gcongr
      exact Real.abs_exp_sub_one_le heps1
    _ ≤ 3 * (2 * (Cfix * s / (n : ℝ) ^ 2)) := by
      exact mul_le_mul hDexp (mul_le_mul_of_nonneg_left heps (by norm_num))
        (by positivity) (by positivity)
    _ = 6 * Cfix * s / (n : ℝ) ^ 2 := by ring

/-- Taking an absolute value outside a restricted Gamma expectation is
bounded by placing it inside. -/
theorem abs_gammaLowerTailExpectation_le_abs (n : ℕ) (f : ℝ → ℝ) :
    |gammaLowerTailExpectation n f| ≤
      gammaLowerTailExpectation n (fun t ↦ |f t|) := by
  let A : Set ℝ := Set.Ioo 0 ((n : ℝ) / 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ w t * f t) (μ := volume.restrict A)
  have hnorm' : |∫ t in A, w t * f t| ≤
      ∫ t in A, w t * |f t| := by
    calc
      |∫ t in A, w t * f t| ≤ ∫ t in A, |w t * f t| := by
        simpa [Real.norm_eq_abs] using hnorm
      _ = ∫ t in A, w t * |f t| := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hw : 0 ≤ w t :=
          mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.1.le n)
        change |w t * f t| = w t * |f t|
        rw [abs_mul, abs_of_nonneg hw]
  rw [gammaLowerTailExpectation, gammaLowerTailExpectation,
    abs_mul, abs_of_nonneg hfac]
  exact mul_le_mul_of_nonneg_left hnorm' hfac

theorem gammaWeightedMatchingPartitionSubOne_integrableOn {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
        (matchingPartition E t⁻¹ - 1)) (Set.Ioi 0) := by
  have hZ := gammaWeightedMatchingPartition_integrableOn E
  have h1 := gammaWeightedInversePow_integrableOn (n := n) (r := 0)
    (Nat.zero_le n)
  have hsub := hZ.sub h1
  refine hsub.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp only [Pi.sub_apply, pow_zero, mul_one]
  ring

/-- Explicit additive permanent approximation, conditional only on the
fixed-`t` cluster estimate. -/
theorem permanent_additive_approximation_of_fixedT {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ Cfix : ℝ}
    (hn : 256 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix)
    (hsmall : 32 * s ≤ n) (hexpsmall : 4 * C₀ * s ≤ n)
    (hfix : FixedTMatchingApproximation E s Cfix) :
    |Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) -
        Real.exp (permanentEigenPotential E n)| ≤
      Cfix * s / (n : ℝ) ^ 2 +
        8000 * C₀ * s / (n : ℝ) ^ 2 +
          (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let Z : ℝ → ℝ := fun t ↦ matchingPartition E t⁻¹
  let Dexp : ℝ → ℝ := fun t ↦ Real.exp (permanentEigenPotential E t)
  let c : ℝ := Cfix * s / (n : ℝ) ^ 2
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hsmall4 : 4 * s ≤ (n : ℝ) := by linarith
  have hc : 0 ≤ c := by positivity
  have hAsub : A ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hwint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n) A := by
    have hbase := (gammaWeightedPow_integrableOn n 0).mono_set hAsub
    refine hbase.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp
  have hZint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Z t) A :=
    (gammaWeightedMatchingPartition_integrableOn E).mono_set hAsub
  have hDbound : ∀ t ∈ A, 0 ≤ permanentEigenPotential E t ∧
      permanentEigenPotential E t ≤ 1 := by
    intro t ht
    have hb := permanentEigenPotential_upperEvent_bounds
      hn1 h hs hC₀ hsmall4 ht
    refine ⟨hb.1, hb.2.trans ?_⟩
    apply (div_le_iff₀ hnR).2
    simpa using hexpsmall
  have hDcont : ContinuousOn Dexp A := by
    exact Real.continuous_exp.comp_continuousOn
      (permanentEigenPotential_continuousOn_upperEvent hn1 h hs hsmall4)
  have hwcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n) A := by
    fun_prop
  have hDint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Dexp t) A := by
    have hdom := hwint.mul_const 3
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Dexp t)
        (volume.restrict A) :=
      (hwcont.mul hDcont).aestronglyMeasurable measurableSet_Ici
    apply Integrable.mono' hdom hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ Real.exp (-t) * t ^ n :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    have he : Dexp t ≤ 3 := by
      exact (Real.exp_le_exp.mpr (hDbound t ht).2).trans Real.exp_one_lt_three.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left he hw
  have hZDint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (Z t - Dexp t)) A := by
    have hsub := hZint.sub hDint
    refine hsub.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp only [Pi.sub_apply]
    ring
  have hcint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (fun _ : ℝ ↦ c) t) A := by
    have hmul := hwint.mul_const c
    refine hmul.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    ring
  have hupperFix : |gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t)| ≤ c := by
    have habs := abs_gammaUpperTailExpectation_le_of_abs_le hn1 hZDint hcint (by
      intro t ht
      exact hfix t ht)
    have hone := gammaUpperTailExpectation_one hn1
    calc
      |gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t)| ≤
          gammaUpperTailExpectation n (fun _ : ℝ ↦ c) := habs
      _ = c * (1 - gammaLowerTailMass n) := by
        rw [show (fun _ : ℝ ↦ c) = fun t ↦ c * (1 : ℝ) by funext; ring,
          gammaUpperTailExpectation_const_mul, hone]
      _ ≤ c := by
        have hm0 := gammaLowerTailMass_nonneg n
        have hm1 : gammaLowerTailMass n ≤ 1 := by
          have hupp0 : 0 ≤ gammaUpperTailExpectation n (fun _ : ℝ ↦ 1) := by
            rw [gammaUpperTailExpectation]
            apply mul_nonneg (by positivity)
            apply setIntegral_nonneg measurableSet_Ici
            intro t ht
            have ht0 : 0 ≤ t := le_trans
              (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
            exact mul_nonneg
              (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)) (by norm_num)
          rw [gammaUpperTailExpectation_one hn1] at hupp0
          linarith
        nlinarith
  have hDminusOneInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (Dexp t - 1)) A := by
    have hsub := hDint.sub hwint
    refine hsub.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp only [Pi.sub_apply]
    ring
  have hZDdecomp : gammaUpperTailExpectation n (fun t ↦ Z t - 1) =
      gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t) +
        gammaUpperTailExpectation n (fun t ↦ Dexp t - 1) := by
    calc
      gammaUpperTailExpectation n (fun t ↦ Z t - 1) =
          gammaUpperTailExpectation n
            (fun t ↦ (Z t - Dexp t) + (Dexp t - 1)) := by
        apply gammaUpperTailExpectation_congr
        intro t ht
        ring
      _ = _ := gammaUpperTailExpectation_add _ _ hZDint hDminusOneInt
  have hGammaD :=
    gammaUpperTailExpectation_exp_permanentEigenPotential_sub_le_polynomial
      hn h hs hC₀ hsmall4 hexpsmall
  have hlower := gammaLowerTailExpectation_abs_matching_sub_one_le
    hn3 h hs hsmall
  have hlowerSigned :
      |gammaLowerTailExpectation n (fun t ↦ Z t - 1)| ≤
        (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by
    exact (abs_gammaLowerTailExpectation_le_abs n (fun t ↦ Z t - 1)).trans hlower
  have hdiffInt := gammaWeightedMatchingPartitionSubOne_integrableOn E
  have hsplit := gammaExpectation_eq_lower_add_upper hn1
    (fun t : ℝ ↦ Z t - 1) hdiffInt
  have hGammaZ : gammaExpectation n Z =
      1 + gammaLowerTailExpectation n (fun t ↦ Z t - 1) +
        gammaUpperTailExpectation n (fun t ↦ Z t - 1) := by
    have h1 := gammaWeightedPow_integrableOn n 0
    have hadd := gammaExpectation_add (fun _ : ℝ ↦ 1)
      (fun t ↦ Z t - 1) (by simpa using h1) hdiffInt
    have hcongr : gammaExpectation n Z =
        gammaExpectation n (fun t ↦ 1 + (Z t - 1)) := by
      apply gammaExpectation_congr
      intro t ht
      ring
    rw [hcongr, hadd, gammaExpectation_one, hsplit]
    ring
  rw [← gamma_representation E]
  rw [hGammaZ, hZDdecomp]
  rw [show 1 + gammaLowerTailExpectation n (fun t ↦ Z t - 1) +
      (gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t) +
        gammaUpperTailExpectation n (fun t ↦ Dexp t - 1)) -
        Real.exp (permanentEigenPotential E n) =
      gammaLowerTailExpectation n (fun t ↦ Z t - 1) +
        gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t) +
          (gammaUpperTailExpectation n (fun t ↦ Dexp t - 1) -
            (Real.exp (permanentEigenPotential E n) - 1)) by ring]
  calc
    |gammaLowerTailExpectation n (fun t ↦ Z t - 1) +
        gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t) +
          (gammaUpperTailExpectation n (fun t ↦ Dexp t - 1) -
            (Real.exp (permanentEigenPotential E n) - 1))| ≤
      |gammaLowerTailExpectation n (fun t ↦ Z t - 1)| +
        |gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t)| +
          |gammaUpperTailExpectation n (fun t ↦ Dexp t - 1) -
            (Real.exp (permanentEigenPotential E n) - 1)| := by
      let a := gammaLowerTailExpectation n (fun t ↦ Z t - 1)
      let b := gammaUpperTailExpectation n (fun t ↦ Z t - Dexp t)
      let d := gammaUpperTailExpectation n (fun t ↦ Dexp t - 1) -
        (Real.exp (permanentEigenPotential E n) - 1)
      change |a + b + d| ≤ |a| + |b| + |d|
      exact (abs_add_le (a + b) d).trans
        (add_le_add (abs_add_le a b) le_rfl)
    _ ≤ (n : ℝ) * s * (255 / 256 : ℝ) ^ n + c +
        8000 * C₀ * s / (n : ℝ) ^ 2 := by
      exact add_le_add (add_le_add hlowerSigned hupperFix) hGammaD
    _ = Cfix * s / (n : ℝ) ^ 2 +
        8000 * C₀ * s / (n : ℝ) ^ 2 +
          (n : ℝ) * s * (255 / 256 : ℝ) ^ n := by
      simp only [c]
      ring

end LatinRectangles
