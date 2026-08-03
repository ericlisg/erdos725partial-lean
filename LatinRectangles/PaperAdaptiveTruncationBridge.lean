import LatinRectangles.AdaptiveTruncation
import LatinRectangles.PaperPositiveExcessBounds
import LatinRectangles.PaperClusterBounds
import LatinRectangles.CycleTail

/-!
# The paper's literal adaptive cutoff

This module connects the cutoff
`R = max 3 ⌈4 log n / log (1/q)⌉`, `q = 4 e s / n`, to the finite
truncation APIs used elsewhere in the development.  In particular, it
closes the excess-one, higher-excess, cluster-tail, and cycle-tail estimates
at that literal cutoff for every prescribed nonnegative sublinear line-norm
sequence.
-/

open Filter Asymptotics
open scoped BigOperators Topology

namespace LatinRectangles

/-- Sublinearity of `s` makes the paper's ratio `q = 4 e s/n` tend to zero. -/
theorem tendsto_truncationRatio_zero_of_sublinear
    (s : ℕ → ℝ)
    (hs : Tendsto (fun n : ℕ ↦ s n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ truncationRatio n (s n)) atTop (𝓝 0) := by
  have hmul : Tendsto
      (fun n : ℕ ↦ (4 * Real.exp 1) * (s n / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds (x := (4 * Real.exp 1 : ℝ))).mul hs)
  convert hmul using 1
  ext n
  unfold truncationRatio
  ring

/-- The ninth power of the literal adaptive order is eventually negligible
relative to `n`.  This strengthens the seventh-power statement in the paper
only to meet the reusable finite `ValidTruncationParameters` interface. -/
theorem tendsto_adaptiveTruncationOrder_pow_nine_div
    (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hq : ∀ᶠ n in atTop, truncationRatio n (s n) ≤ 1 / 4) :
    Tendsto (fun n ↦
      (adaptiveTruncationOrder n (s n) : ℝ) ^ 9 / (n : ℝ))
      atTop (nhds 0) := by
  have hR := (adaptiveTruncationOrder_isBigO_log s hs hq).pow 9
  have hlog :
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ 9) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    simpa only [Function.comp_apply, id_eq] using
      (Real.isLittleO_pow_log_id_atTop (n := 9)).comp_tendsto
        (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  exact (hR.trans_isLittleO hlog).tendsto_div_nhds_zero

/-- The cubic cutoff factor divided by `n` also vanishes. -/
theorem tendsto_adaptiveTruncationOrder_pow_three_div
    (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hq : ∀ᶠ n in atTop, truncationRatio n (s n) ≤ 1 / 4) :
    Tendsto (fun n ↦
      (adaptiveTruncationOrder n (s n) : ℝ) ^ 3 / (n : ℝ))
      atTop (nhds 0) := by
  have hR := (adaptiveTruncationOrder_isBigO_log s hs hq).pow 3
  have hlog :
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ 3) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    simpa only [Function.comp_apply, id_eq] using
      (Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto
        (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  exact (hR.trans_isLittleO hlog).tendsto_div_nhds_zero

/-- Every nonnegative sublinear line-norm sequence eventually makes the
paper's literal adaptive cutoff a valid finite truncation parameter. -/
theorem eventually_valid_adaptiveTruncationParameters
    (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ValidTruncationParameters n (s n)
        (adaptiveTruncationOrder n (s n)) := by
  have hqT := tendsto_truncationRatio_zero_of_sublinear s hsublinear
  have hq : ∀ᶠ n in atTop,
      truncationRatio n (s n) ≤ (1 / 4 : ℝ) := by
    filter_upwards [(tendsto_order.1 hqT).2 (1 / 4) (by norm_num)]
      with n hn
    exact hn.le
  have hR9T := tendsto_adaptiveTruncationOrder_pow_nine_div s hs hq
  have hR9small : ∀ᶠ n in atTop,
      (adaptiveTruncationOrder n (s n) : ℝ) ^ 9 / (n : ℝ) < 1 :=
    (tendsto_order.1 hR9T).2 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 2, hs, hq, hR9small]
      with n hn hsn hqn hR9n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR9real : (adaptiveTruncationOrder n (s n) : ℝ) ^ 9 ≤ n := by
    exact ((div_lt_one hnpos).mp hR9n).le
  have hR9nat : (adaptiveTruncationOrder n (s n)) ^ 9 ≤ n := by
    exact_mod_cast hR9real
  refine
    { n_ge_two := hn
      s_nonneg := hsn
      R_ge_three := adaptiveTruncationOrder_ge_three n (s n)
      ratio_le_quarter := hqn
      ratio_pow_le := adaptiveTruncationOrder_ratio_pow_le
        (by omega : 1 ≤ n) hsn hqn
      R_pow_nine_le := hR9nat }

/-- At the adaptive cutoff the paper's activity satisfies the uniform
smallness bound used in the excess-one sum. -/
theorem eventually_theta_le_one_sixteenth_adaptive
    (s t : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0))
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ t n) :
    ∀ᶠ n in atTop, s n / t n ≤ (1 / 16 : ℝ) := by
  have hp := eventually_valid_adaptiveTruncationParameters s hs hsublinear
  filter_upwards [hp, ht] with n hpn htn
  exact theta_le_one_sixteenth_of_validTruncationParameters hpn htn

/-- The paper's excess-one estimate, instantiated at its literal adaptive
cutoff. -/
theorem eventually_paperExcessOneContribution_adaptive_le
    (E : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (s t : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, SmallLineNormConditions (E n) (s n) C₀)
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ t n) :
    ∀ᶠ n in atTop,
      paperExcessOneContribution (E n) (t n)
          (adaptiveTruncationOrder n (s n)) ≤
        paperExcessOneConstant C₀ * (s n / t n) / (n : ℝ) := by
  have hp := eventually_valid_adaptiveTruncationParameters s hs hsublinear
  filter_upwards [hp, hE, ht] with n hpn hEn htn
  exact paperExcessOneContribution_le
    (le_trans (by norm_num) hpn.n_ge_two) hEn
    hpn.s_nonneg hC₀ htn
      (theta_le_one_sixteenth_of_validTruncationParameters hpn htn)

/-- The paper's uniform higher-excess little-`o` conclusion at the literal
adaptive cutoff. -/
theorem paperHigherExcessContribution_adaptive_isLittleO
    (E : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (s t : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, SmallLineNormConditions (E n) (s n) C₀)
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ t n) :
    (fun n ↦ paperHigherExcessContribution (E n) (t n)
        (adaptiveTruncationOrder n (s n))) =o[atTop]
      (fun n ↦ (s n / t n) / (n : ℝ)) := by
  let R : ℕ → ℕ := fun n ↦ adaptiveTruncationOrder n (s n)
  have hqT := tendsto_truncationRatio_zero_of_sublinear s hsublinear
  have hq : ∀ᶠ n in atTop,
      truncationRatio n (s n) ≤ (1 / 4 : ℝ) := by
    filter_upwards [(tendsto_order.1 hqT).2 (1 / 4) (by norm_num)]
      with n hn
    exact hn.le
  have hR7 : Tendsto (fun n ↦ (R n : ℝ) ^ 7 / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [R] using
      tendsto_adaptiveTruncationOrder_pow_seven_div s hs hq
  have hR3 := tendsto_adaptiveTruncationOrder_pow_three_div s hs hq
  have hxT : Tendsto
      (fun n ↦ 8 * C₀ * (R n : ℝ) ^ 3 / (n : ℝ))
      atTop (𝓝 0) := by
    have hmul := hR3.const_mul (8 * C₀)
    convert hmul using 1
    · ext n
      dsimp only [R]
      ring
    · simp
  have hx : ∀ᶠ n in atTop,
      8 * C₀ * (R n : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 2 : ℝ) := by
    filter_upwards [(tendsto_order.1 hxT).2 (1 / 2) (by norm_num)]
      with n hn
    exact hn.le
  have hp := eventually_valid_adaptiveTruncationParameters s hs hsublinear
  have hdata : ∀ᶠ n in atTop,
      1 ≤ n ∧ SmallLineNormConditions (E n) (s n) C₀ ∧
      0 ≤ s n ∧ (n : ℝ) / 2 ≤ t n ∧ s n / t n ≤ 1 ∧
      8 * C₀ * (R n : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 2 : ℝ) := by
    filter_upwards [hp, hE, ht, hx] with n hpn hEn htn hxn
    exact ⟨le_trans (by norm_num) hpn.n_ge_two, hEn, hpn.s_nonneg, htn,
      (theta_le_one_sixteenth_of_validTruncationParameters hpn htn).trans
        (by norm_num), hxn⟩
  simpa only [R] using
    paperHigherExcessContribution_isLittleO R E s t C₀ hC₀ hR7 hdata

/-- The absolute matching-cluster tail has the paper's `8 s n⁻⁴` bound
at the literal adaptive cutoff. -/
theorem eventually_absoluteMatchingClusterTail_adaptive_le
    (E : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (s t : ℕ → ℝ) (C₀ : ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, SmallLineNormConditions (E n) (s n) C₀)
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ t n) :
    ∀ᶠ n in atTop,
      (∑' k : ℕ,
        absoluteClusterTerm matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (fun p ↦ |matchingCellActivity (E n) (t n)⁻¹ p|)
          (adaptiveTruncationOrder n (s n) + k + 1)) ≤
        8 * s n * ((n : ℝ)⁻¹) ^ 4 := by
  have hp := eventually_valid_adaptiveTruncationParameters s hs hsublinear
  filter_upwards [hp, hE, ht] with n hpn hEn htn
  exact absoluteMatchingClusterTerm_tail_le_adaptive_cutoff hpn.n_pos
    hpn.s_nonneg hEn htn
      (hpn.ratio_le_quarter.trans (by norm_num)) hpn.ratio_pow_le

/-- The determinant cycle tail at the literal adaptive cutoff has the
paper's required `O(s/n²)` bound, with explicit constant `4 C₀`. -/
theorem eventually_permanentCycleTail_adaptive_le
    (E : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (s t : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ))
      atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, SmallLineNormConditions (E n) (s n) C₀)
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ t n) :
    ∀ᶠ n in atTop,
      |∑' k : ℕ, permanentCycleSeriesTerm (E n) (t n)
          (adaptiveTruncationOrder n (s n) / 2 + k)| ≤
        4 * C₀ * s n / (n : ℝ) ^ 2 := by
  have hp := eventually_valid_adaptiveTruncationParameters s hs hsublinear
  filter_upwards [hp, hE, ht] with n hpn hEn htn
  exact tsum_permanentCycleSeriesTerm_tail_le_clusterCutoff
    hpn hEn hC₀ htn

end LatinRectangles
