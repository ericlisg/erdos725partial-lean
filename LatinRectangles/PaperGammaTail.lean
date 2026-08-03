import LatinRectangles.GammaTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential form of the lower Gamma-tail estimate

`GammaTail` proves an explicit geometric estimate.  This module packages it
in the `C s exp (-c n)` form used by the named lemma in the paper.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- The concrete exponential decay rate used below. -/
noncomputable def lowerGammaExponentialRate : ℝ := 1 / 512

theorem lowerGammaExponentialRate_pos : 0 < lowerGammaExponentialRate := by
  unfold lowerGammaExponentialRate
  norm_num

private theorem geometric_lower_gamma_le_exp (n : ℕ) :
    (255 / 256 : ℝ) ^ n ≤
      Real.exp (-(n : ℝ) / 256) := by
  have hbase : (255 / 256 : ℝ) ≤ Real.exp (-(1 : ℝ) / 256) := by
    have h := Real.one_sub_le_exp_neg (1 / 256 : ℝ)
    norm_num at h ⊢
    exact h
  calc
    (255 / 256 : ℝ) ^ n ≤
        (Real.exp (-(1 : ℝ) / 256)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hbase n
    _ = Real.exp (-(n : ℝ) / 256) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private theorem eventually_nat_mul_half_exponential_le_one :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * Real.exp (-(n : ℝ) / 512) ≤ 1 := by
  have htReal : Tendsto
      (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-(1 / 512 : ℝ) * x))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      1 (1 / 512) (by norm_num)
  have ht : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ) / 512))
      atTop (𝓝 0) := by
    simpa [Real.rpow_one, div_eq_mul_inv, mul_comm] using
      htReal.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.1 ht).2 1 zero_lt_one] with n hn
  exact hn.le

/-- The explicit geometric lower-tail bound implies the paper's exponential
form, with constants `CΓ = 1` and `cΓ = 1/512`, beyond an absolute threshold. -/
theorem eventually_gammaLowerTailExpectation_exponential {C₀ : ℝ} :
    ∀ᶠ n : ℕ in atTop, ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
      SmallLineNormConditions E s C₀ → 0 ≤ s → 32 * s ≤ (n : ℝ) →
        gammaLowerTailExpectation n
            (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
          s * Real.exp (-lowerGammaExponentialRate * (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    eventually_nat_mul_half_exponential_le_one] with n hn hpoly
  intro E s hE hs hsmall
  have hgeom := gammaLowerTailExpectation_abs_matching_sub_one_le
    hn hE hs hsmall
  have hpow := geometric_lower_gamma_le_exp n
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hfirst :
      (n : ℝ) * s * (255 / 256 : ℝ) ^ n ≤
        (n : ℝ) * s * Real.exp (-(n : ℝ) / 256) := by
    gcongr
  calc
    gammaLowerTailExpectation n
        (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
        (n : ℝ) * s * (255 / 256 : ℝ) ^ n := hgeom
    _ ≤ (n : ℝ) * s * Real.exp (-(n : ℝ) / 256) := hfirst
    _ = (s * Real.exp (-(n : ℝ) / 512)) *
          ((n : ℝ) * Real.exp (-(n : ℝ) / 512)) := by
      rw [show -(n : ℝ) / 256 =
          -(n : ℝ) / 512 + -(n : ℝ) / 512 by ring,
        Real.exp_add]
      ring
    _ ≤ (s * Real.exp (-(n : ℝ) / 512)) * 1 := by
      gcongr
    _ = s * Real.exp (-lowerGammaExponentialRate * (n : ℝ)) := by
      unfold lowerGammaExponentialRate
      rw [show -(1 / 512 : ℝ) * (n : ℝ) = -(n : ℝ) / 512 by ring]
      ring

/-- Paper-level lower-Gamma-tail lemma, uniform over every prescribed
sublinear line-norm envelope.  The constants are explicit and independent of
the envelope and of the individual matrix. -/
theorem exists_threshold_lower_gamma_tail_exponential
    (η : ℕ → ℝ) {C₀ : ℝ}
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
        SmallLineNormConditions E s C₀ → 0 ≤ s →
          s ≤ η n * (n : ℝ) →
            gammaLowerTailExpectation n
                (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
              s * Real.exp (-lowerGammaExponentialRate * (n : ℝ)) := by
  have hηsmall : ∀ᶠ n in atTop, η n ≤ (1 / 32 : ℝ) := by
    filter_upwards [(tendsto_order.1 hη).2 (1 / 32) (by norm_num)]
      with n hn
    exact hn.le
  have hev := eventually_gammaLowerTailExpectation_exponential (C₀ := C₀)
  have hall : ∀ᶠ n in atTop,
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
        SmallLineNormConditions E s C₀ → 0 ≤ s →
          s ≤ η n * (n : ℝ) →
            gammaLowerTailExpectation n
                (fun t ↦ |matchingPartition E t⁻¹ - 1|) ≤
              s * Real.exp (-lowerGammaExponentialRate * (n : ℝ)) := by
    filter_upwards [hη0, hηsmall, hev, eventually_gt_atTop (0 : ℕ)]
        with n hηn hηnSmall hnTail hnpos
    intro E s hE hs hsη
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hline : 32 * s ≤ (n : ℝ) := by
      calc
        32 * s ≤ 32 * (η n * (n : ℝ)) := by gcongr
        _ ≤ 32 * ((1 / 32 : ℝ) * (n : ℝ)) := by gcongr
        _ = (n : ℝ) := by ring
    exact hnTail E s hE hs hline
  rw [eventually_atTop] at hall
  exact hall

end LatinRectangles
