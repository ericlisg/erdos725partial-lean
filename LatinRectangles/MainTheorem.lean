import LatinRectangles.ConnectedPrefixIdentity

/-!
# Unconditional sublinear Latin-rectangle asymptotics

The alternating-cycle enumeration and connected-prefix identity discharge the
last hypothesis of the analytic and enumerative assembly.  The statements in
this file are therefore unconditional versions of all headline conclusions.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- The exact residual fixed-scale decomposition is eventually uniform over
every prescribed sublinear height range. -/
theorem eventualResidualFixedTErrorDecomposition
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    EventualResidualFixedTErrorDecomposition K :=
  eventualResidualFixedTErrorDecomposition_of_universalConnectedPrefixIdentity
    universalConnectedPrefixIdentity K hK

/-- Uniform refined logarithmic bound with the paper's `O(k²/n²)` rate. -/
theorem uniform_refined_log_bound
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
  conditional_uniform_refined_log_bound K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Uniform logarithmic bound for the headline Godsil--McKay
normalization, including its exact finite normalization correction. -/
theorem uniform_coarse_log_bound
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) :=
  conditional_uniform_coarse_log_bound K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Uniform headline logarithmic bound on the paper's simplified `O(k/n)`
scale. -/
theorem uniform_coarse_log_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ) :=
  conditional_uniform_coarse_log_rate K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Explicit uniform refined relative rate `O(k²/n²)`. -/
theorem uniform_refined_relative_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| ≤
        2 * conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
  conditional_uniform_refined_relative_rate K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Explicit uniform headline relative rate `O(k/n)`. -/
theorem uniform_coarse_relative_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| ≤
        2 * (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ) :=
  conditional_uniform_coarse_relative_rate K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Uniform refined relative convergence on every sublinear range. -/
theorem uniform_refined_relative_convergence
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε :=
  conditional_uniform_refined_relative_convergence K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Uniform headline relative convergence on every sublinear range. -/
theorem uniform_coarse_relative_convergence
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε :=
  conditional_uniform_coarse_relative_convergence K hK
    (eventualResidualFixedTErrorDecomposition K hK)

/-- Pointwise refined asymptotic along any height sequence eventually lying
below a prescribed sublinear envelope. -/
theorem refined_pointwise_asymptotic
    (K k : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, k n ≤ K n) :
    Tendsto (fun n ↦ (rectangleCount (k n) n : ℝ) /
      refinedNormalization (k n) n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop,
      k n ≤ K n ∧
        |(rectangleCount (k n) n : ℝ) /
          refinedNormalization (k n) n - 1| < ε := by
    filter_upwards [hk, uniform_refined_relative_convergence K hK ε hε]
        with n hkn hconv
    exact ⟨hkn, hconv (k n) hkn⟩
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).2⟩

/-- Pointwise headline Godsil--McKay asymptotic along any height sequence
eventually lying below a prescribed sublinear envelope. -/
theorem coarse_pointwise_asymptotic
    (K k : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, k n ≤ K n) :
    Tendsto (fun n ↦ (rectangleCount (k n) n : ℝ) /
      coarseNormalization (k n) n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop,
      k n ≤ K n ∧
        |(rectangleCount (k n) n : ℝ) /
          coarseNormalization (k n) n - 1| < ε := by
    filter_upwards [hk, uniform_coarse_relative_convergence K hK ε hε]
        with n hkn hconv
    exact ⟨hkn, hconv (k n) hkn⟩
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).2⟩

/-- Direct refined asymptotic for every sublinear height sequence. -/
theorem refined_pointwise_asymptotic_of_sublinear
    (k : ℕ → ℕ)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rectangleCount (k n) n : ℝ) /
      refinedNormalization (k n) n) atTop (𝓝 1) :=
  refined_pointwise_asymptotic k k hk (by
    filter_upwards [] with n
    exact le_rfl)

/-- Direct Godsil--McKay asymptotic `L(k,n) ∼ A(k,n)` for every sublinear
height sequence, as stated in the paper's relative-form corollary. -/
theorem coarse_pointwise_asymptotic_of_sublinear
    (k : ℕ → ℕ)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rectangleCount (k n) n : ℝ) /
      coarseNormalization (k n) n) atTop (𝓝 1) :=
  coarse_pointwise_asymptotic k k hk (by
    filter_upwards [] with n
    exact le_rfl)

/-- Bundled unconditional headline theorem. -/
theorem main_theorem
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| ≤
        2 * conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ)) ∧
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| ≤
        2 * (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ)) := by
  exact ⟨uniform_refined_log_bound K hK,
    uniform_refined_relative_rate K hK,
    uniform_coarse_log_rate K hK,
    uniform_coarse_relative_rate K hK⟩

end LatinRectangles
