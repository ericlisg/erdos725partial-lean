import LatinRectangles.OneStepEnumeration
import LatinRectangles.SublinearRates

/-!
# Uniform sublinear enumeration from fixed-scale residual estimates

This module packages the final deterministic/asymptotic handoff.  Its only
input is an eventual fixed-`t` matching approximation, uniform over all
residual Latin rectangles below the prescribed sublinear height.
-/

open Filter
open scoped Topology

namespace LatinRectangles

theorem eventually_sixtyFour_mul_le_of_sublinear (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 64 * K n ≤ n := by
  have hscaled : Tendsto
      (fun n : ℕ ↦ (((64 * K n : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n : ℕ ↦ (64 : ℝ) * ((K n : ℝ) / (n : ℝ)))
        atTop (𝓝 ((64 : ℝ) * 0)) :=
      tendsto_const_nhds.mul hK
    simpa [Nat.cast_mul, mul_div_assoc] using hmul
  filter_upwards [eventually_lt_self_of_sublinear (fun n ↦ 64 * K n) hscaled]
    with n hn
  exact hn.le

/-- Uniform fixed-scale matching estimates imply the one-row relative error
needed by the exact enumeration telescope. -/
theorem eventually_one_step_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        oneStepMainConstant Cfix * (m : ℝ) / (n : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1024 : ℕ),
    eventually_sixtyFour_mul_le_of_sublinear K hsublinear,
    hfix] with n hn hline hfixn
  intro m hm
  have hmk : m < K n := Finset.mem_range.mp hm
  have hmline : 64 * m ≤ n := by omega
  have hstep := one_step_relative_error_le_of_fixedT_polynomial_all
    hn hmline hCfix (hfixn m hm)
  simpa [extensionRatio, oneStepMainConstant] using hstep

/-- The paper's uniform logarithmic estimate, conditional only on the
eventual residual fixed-`t` approximation supplied by the analytic part. -/
theorem eventually_uniform_log_bound_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        oneStepMainConstant Cfix * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  exact eventually_uniform_log_bound_of_one_step K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- Uniform logarithmic estimate for the original Godsil--McKay
normalization, obtained from the same residual fixed-scale approximation. -/
theorem eventually_uniform_coarse_log_bound_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        oneStepMainConstant Cfix * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) := by
  exact eventually_uniform_coarse_log_bound_of_one_step K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- The headline logarithmic estimate simplified to the paper's
`O(k/n)` scale. -/
theorem eventually_uniform_coarse_log_rate_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        (oneStepMainConstant Cfix + 1) * (k : ℝ) / (n : ℝ) := by
  exact eventually_uniform_coarse_log_rate_of_one_step K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- Uniform relative convergence on every prescribed sublinear range. -/
theorem eventually_uniform_relative_convergence_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε := by
  exact eventually_uniform_relative_convergence K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- Uniform relative convergence for the original Godsil--McKay
normalization on every prescribed sublinear height range. -/
theorem eventually_uniform_coarse_relative_convergence_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε := by
  exact eventually_uniform_coarse_relative_convergence K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- The refined relative form with the explicit `O(k²/n²)` rate asserted in
the paper. -/
theorem eventually_uniform_refined_relative_rate_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| ≤
        2 * oneStepMainConstant Cfix * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  exact eventually_uniform_refined_relative_rate_of_one_step K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

/-- The headline relative form with the explicit `O(k/n)` rate asserted in
the paper. -/
theorem eventually_uniform_coarse_relative_rate_of_uniform_fixedT
    (K : ℕ → ℕ) {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hfix : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n Cfix) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| ≤
        2 * (oneStepMainConstant Cfix + 1) * (k : ℝ) / (n : ℝ) := by
  exact eventually_uniform_coarse_relative_rate_of_one_step K
    (oneStepMainConstant_nonneg hCfix) hsublinear
    (eventually_one_step_of_uniform_fixedT K hCfix hsublinear hfix)

end LatinRectangles
