import LatinRectangles.OneStepRigidity
import LatinRectangles.SublinearAsymptotic

/-!
# The pointwise residual permanent in logarithmic form

This file isolates the deterministic specialization of a normalized
permanent logarithm estimate to the residual graph of a Latin rectangle.
The analytic permanent theorem only has to bound the one normalized error
defined below; all scaling and logarithmic identities are exact here.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- The error in the logarithmic permanent approximation after the residual
matrix has been normalized to `J + E`. -/
noncomputable def residualPermanentLogError {k n : ℕ}
    (R : LatinRectangle k n) : ℝ :=
  Real.log
      (Matrix.permanent (allOnesMatrix n + residualDeviation R) /
        (n.factorial : ℝ)) -
    determinantPotential R

/-- The normalized residual permanent is strictly positive. -/
theorem normalizedResidualPermanent_pos {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    0 < Matrix.permanent (allOnesMatrix n + residualDeviation R) /
      (n.factorial : ℝ) := by
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hscale :
      0 < ((((n - k : ℕ) : ℝ) / n) ^ n) :=
    pow_pos (div_pos hd hn) n
  have hproduct :
      0 < ((((n - k : ℕ) : ℝ) / n) ^ n) *
          Matrix.permanent (allOnesMatrix n + residualDeviation R) := by
    rw [← extensionCount_scaled_permanent hkn R]
    exact extensionCount_cast_pos hkn R
  exact div_pos (pos_of_mul_pos_right hproduct hscale.le) (by positivity)

/-- Exact paper-form decomposition of the pointwise extension logarithm.
The determinant potential is `-log det(I-CᵀC/d²)/2`, so the last summand
is precisely the remainder in the pointwise residual permanent proposition. -/
theorem log_extensionCount_eq_paper_formula_add_error {k n : ℕ}
    (hkn : k < n) (R : LatinRectangle k n) :
    Real.log (extensionCount R : ℝ) =
      Real.log (n.factorial : ℝ) +
        (n : ℝ) * Real.log (((n - k : ℕ) : ℝ) / n) +
        determinantPotential R + residualPermanentLogError R := by
  let b : ℝ := (((n - k : ℕ) : ℝ) / n)
  let p : ℝ := Matrix.permanent
    (allOnesMatrix n + residualDeviation R)
  let f : ℝ := n.factorial
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hb : 0 < b := div_pos hd hn
  have hf : 0 < f := by positivity
  have hpdiv : 0 < p / f := by
    simpa only [p, f] using normalizedResidualPermanent_pos hkn R
  have hp : 0 < p := (div_pos_iff_of_pos_right hf).mp hpdiv
  have hext : (extensionCount R : ℝ) = b ^ n * p := by
    simpa only [b, p] using extensionCount_scaled_permanent hkn R
  have hlogp : Real.log p = Real.log f + Real.log (p / f) := by
    rw [Real.log_div hp.ne' hf.ne']
    ring
  rw [hext, Real.log_mul (pow_ne_zero n hb.ne') hp.ne',
    Real.log_pow, hlogp]
  unfold residualPermanentLogError
  change (n : ℝ) * Real.log b +
      (Real.log f + Real.log (p / f)) =
    Real.log f + (n : ℝ) * Real.log b + determinantPotential R +
      (Real.log (p / f) - determinantPotential R)
  ring

/-- A uniform normalized residual-permanent logarithm estimate.  This is the
direct specialization target for the generic small-line permanent theorem. -/
def EventualNormalizedResidualPermanentLogBound
    (K : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ m ≤ K n, ∀ R : LatinRectangle m n,
    |residualPermanentLogError R| ≤ C * (m : ℝ) / (n : ℝ) ^ 2

/-- The paper's pointwise residual permanent proposition, with an explicit
uniform error constant and an existential remainder in its displayed
logarithmic identity. -/
def EventualPointwiseResidualPermanentLogFormula
    (K : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ m ≤ K n, ∀ R : LatinRectangle m n,
    ∃ δ : ℝ,
      Real.log (extensionCount R : ℝ) =
          Real.log (n.factorial : ℝ) +
            (n : ℝ) * Real.log (((n - m : ℕ) : ℝ) / n) +
            determinantPotential R + δ ∧
        |δ| ≤ C * (m : ℝ) / (n : ℝ) ^ 2

/-- The normalized residual logarithm bound implies the exact paper-form
pointwise proposition; this step contains no further analytic estimate. -/
theorem eventualPointwiseResidualPermanentLogFormula_of_bound
    {K : ℕ → ℕ} {C : ℝ}
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hbound : EventualNormalizedResidualPermanentLogBound K C) :
    EventualPointwiseResidualPermanentLogFormula K C := by
  have hlt := eventually_lt_self_of_sublinear K hK
  filter_upwards [hbound, hlt] with n hboundn hltn
  intro m hm R
  have hmn : m < n := lt_of_le_of_lt hm hltn
  exact ⟨residualPermanentLogError R,
    log_extensionCount_eq_paper_formula_add_error hmn R, hboundn m hm R⟩

end LatinRectangles
