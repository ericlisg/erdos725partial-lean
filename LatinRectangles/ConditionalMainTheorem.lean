import LatinRectangles.ResidualFixedTAssembly

/-!
# Conditional completion of the Latin-rectangle theorem

All analytic and enumerative estimates are assembled here.  The sole input
left visible is the eventual exact residual error decomposition.
-/

open Filter
open scoped Topology

namespace LatinRectangles

noncomputable def conditionalResidualFixedTConstant : ℝ :=
  6 * (positiveExcessTruncationConstant 1 + 96 + 4)

noncomputable def conditionalOneStepConstant : ℝ :=
  oneStepMainConstant conditionalResidualFixedTConstant

theorem conditionalResidualFixedTConstant_nonneg :
    0 ≤ conditionalResidualFixedTConstant := by
  unfold conditionalResidualFixedTConstant
  have hpos := positiveExcessTruncationConstant_nonneg 1
  positivity

theorem conditionalOneStepConstant_nonneg :
    0 ≤ conditionalOneStepConstant := by
  unfold conditionalOneStepConstant
  exact oneStepMainConstant_nonneg conditionalResidualFixedTConstant_nonneg

/-- The remaining exact combinatorial input, uniformly over every residual
matrix below the prescribed height. -/
def EventualResidualFixedTErrorDecomposition (K : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
    ∀ R : LatinRectangle m n,
      FixedTErrorDecomposition (residualDeviation R)
        (standardTruncationOrder n)

private theorem conditional_eventually_uniform_fixedT
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n
        conditionalResidualFixedTConstant := by
  have hraw :=
    eventually_uniformResidualFixedTMatchingApproximation_of_decomposition
      K hK hdecomp
  simpa only [conditionalResidualFixedTConstant] using hraw

/-- Uniform refined logarithmic estimate on every prescribed sublinear
height range. -/
theorem conditional_uniform_refined_log_bound
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hbound := eventually_uniform_log_bound_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  simpa only [conditionalOneStepConstant] using hbound

/-- Uniform logarithmic estimate for the original Godsil--McKay
normalization, including the explicit finite normalization-correction term. -/
theorem conditional_uniform_coarse_log_bound
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hbound := eventually_uniform_coarse_log_bound_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  simpa only [conditionalOneStepConstant] using hbound

/-- The headline logarithmic estimate on its simplified `O(k/n)` scale. -/
theorem conditional_uniform_coarse_log_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ) := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hbound := eventually_uniform_coarse_log_rate_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  simpa only [conditionalOneStepConstant] using hbound

/-- Quantitative refined relative error, with the absolute
`O(k²/n²)` constant displayed. -/
theorem conditional_uniform_refined_relative_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| ≤
        2 * conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hbound := eventually_uniform_refined_relative_rate_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  simpa only [conditionalOneStepConstant] using hbound

/-- Quantitative headline relative error, with the absolute `O(k/n)`
constant displayed. -/
theorem conditional_uniform_coarse_relative_rate
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| ≤
        2 * (conditionalOneStepConstant + 1) * (k : ℝ) / (n : ℝ) := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hbound := eventually_uniform_coarse_relative_rate_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  simpa only [conditionalOneStepConstant] using hbound

/-- Uniform relative convergence for the refined normalization. -/
theorem conditional_uniform_refined_relative_convergence
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε := by
  exact eventually_uniform_relative_convergence_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK
    (conditional_eventually_uniform_fixedT K hK hdecomp)

/-- Uniform relative convergence for the coarser Godsil--McKay
normalization appearing in the headline theorem. -/
theorem conditional_uniform_coarse_relative_convergence
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε := by
  have hfix := conditional_eventually_uniform_fixedT K hK hdecomp
  have hstep := eventually_one_step_of_uniform_fixedT K
    conditionalResidualFixedTConstant_nonneg hK hfix
  exact eventually_uniform_coarse_relative_convergence K
    conditionalOneStepConstant_nonneg hK hstep

/-- Bundled conditional form of the paper's three principal uniform
conclusions. -/
theorem conditional_main_theorem
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hdecomp : EventualResidualFixedTErrorDecomposition K) :
    (∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        conditionalOneStepConstant * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε) := by
  exact ⟨conditional_uniform_refined_log_bound K hK hdecomp,
    conditional_uniform_refined_relative_convergence K hK hdecomp,
    conditional_uniform_coarse_relative_convergence K hK hdecomp⟩

end LatinRectangles
