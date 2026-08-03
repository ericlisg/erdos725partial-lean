import LatinRectangles.FixedTErrorAssembly
import LatinRectangles.ConnectedPrefixIdentity
import LatinRectangles.Enumeration
import LatinRectangles.OneStepRigidity

/-!
# The small-line permanent theorem in logarithmic form

This module converts the additive Gamma-averaged permanent estimate into the
logarithmic determinant approximation stated in the paper.  Its weakest
input is the fixed-scale logarithmic approximation; the exact cycle-sector
decomposition can be used separately to supply that input.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- The explicit additive-error constant after exponentiating a fixed-scale
logarithmic error and absorbing the geometric Gamma tail. -/
noncomputable def permanentAdditiveApproximationConstant
    (C₀ Cfix : ℝ) : ℝ :=
  6 * Cfix + 8000 * C₀ + (1024 : ℝ) ^ 3

/-- The logarithmic conversion costs one further factor two. -/
noncomputable def permanentLogApproximationConstant
    (C₀ Cfix : ℝ) : ℝ :=
  2 * permanentAdditiveApproximationConstant C₀ Cfix

theorem permanentAdditiveApproximationConstant_nonneg {C₀ Cfix : ℝ}
    (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix) :
    0 ≤ permanentAdditiveApproximationConstant C₀ Cfix := by
  unfold permanentAdditiveApproximationConstant
  positivity

theorem permanentLogApproximationConstant_nonneg {C₀ Cfix : ℝ}
    (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix) :
    0 ≤ permanentLogApproximationConstant C₀ Cfix := by
  unfold permanentLogApproximationConstant
  exact mul_nonneg (by norm_num)
    (permanentAdditiveApproximationConstant_nonneg hC₀ hCfix)

/-- Finite logarithmic permanent approximation from the weakest analytic
fixed-scale input.  No division by `s` occurs, so the statement and proof
also cover `s = 0`. -/
theorem permanent_log_approximation_of_fixedTLog {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ Cfix : ℝ}
    (hn : 1024 ≤ n) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix)
    (hsmall : 32 * s ≤ (n : ℝ))
    (hexpsmall : 4 * C₀ * s ≤ (n : ℝ))
    (hfixedSmall : Cfix * s / (n : ℝ) ^ 2 ≤ 1)
    (hadditiveSmall :
      permanentAdditiveApproximationConstant C₀ Cfix * s /
          (n : ℝ) ^ 2 ≤ 1 / 2)
    (hlog : FixedTLogApproximation E s Cfix) :
    let p := Matrix.permanent (allOnesMatrix n + E) /
      (n.factorial : ℝ)
    0 < p ∧
      |Real.log p - permanentEigenPotential E n| ≤
        permanentLogApproximationConstant C₀ Cfix * s / (n : ℝ) ^ 2 := by
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn256 : 256 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  have hsmall4 : 4 * s ≤ (n : ℝ) := by linarith
  have hmatch : FixedTMatchingApproximation E s (6 * Cfix) :=
    fixedTMatchingApproximation_of_log hn1 hE hs hC₀ hCfix
      hsmall4 hexpsmall hfixedSmall hlog
  have hraw := permanent_additive_approximation_of_fixedT
    hn256 hE hs hC₀ (mul_nonneg (by norm_num) hCfix)
      hsmall hexpsmall hmatch
  have hgeom := two_fifty_five_over_two_fifty_six_pow_le_inv_cube hn
  have htail :
      (n : ℝ) * s * (255 / 256 : ℝ) ^ n ≤
        (1024 : ℝ) ^ 3 * s / (n : ℝ) ^ 2 := by
    calc
      (n : ℝ) * s * (255 / 256 : ℝ) ^ n ≤
          (n : ℝ) * s * ((1024 : ℝ) ^ 3 / (n : ℝ) ^ 3) := by
        exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg hnR.le hs)
      _ = (1024 : ℝ) ^ 3 * s / (n : ℝ) ^ 2 := by
        field_simp [hnR.ne']
  have hadd :
      |Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) -
          Real.exp (permanentEigenPotential E n)| ≤
        permanentAdditiveApproximationConstant C₀ Cfix * s /
          (n : ℝ) ^ 2 := by
    refine hraw.trans ?_
    calc
      6 * Cfix * s / (n : ℝ) ^ 2 +
            8000 * C₀ * s / (n : ℝ) ^ 2 +
            (n : ℝ) * s * (255 / 256 : ℝ) ^ n ≤
          6 * Cfix * s / (n : ℝ) ^ 2 +
            8000 * C₀ * s / (n : ℝ) ^ 2 +
            (1024 : ℝ) ^ 3 * s / (n : ℝ) ^ 2 := by
        gcongr
      _ = permanentAdditiveApproximationConstant C₀ Cfix * s /
            (n : ℝ) ^ 2 := by
        unfold permanentAdditiveApproximationConstant
        ring
  have hDnonneg : 0 ≤ permanentEigenPotential E n := by
    exact (permanentEigenPotential_upperEvent_bounds hn1 hE hs hC₀
      hsmall4 (by nlinarith : (n : ℝ) / 2 ≤ n)).1
  have hexpOne : 1 ≤ Real.exp (permanentEigenPotential E n) :=
    Real.one_le_exp hDnonneg
  have haddHalf :
      |Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) -
          Real.exp (permanentEigenPotential E n)| ≤ 1 / 2 :=
    hadd.trans hadditiveSmall
  have hpHalf : (1 / 2 : ℝ) ≤
      Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) := by
    have hlower := (abs_le.mp haddHalf).1
    linarith
  have hp : 0 < Matrix.permanent (allOnesMatrix n + E) /
      (n.factorial : ℝ) := lt_of_lt_of_le (by norm_num) hpHalf
  have hexp : 0 < Real.exp (permanentEigenPotential E n) := Real.exp_pos _
  let x : ℝ :=
    (Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ)) /
      Real.exp (permanentEigenPotential E n)
  have hx : 0 < x := div_pos hp hexp
  have hxerr : |x - 1| ≤
      permanentAdditiveApproximationConstant C₀ Cfix * s /
        (n : ℝ) ^ 2 := by
    have hid : x - 1 =
        (Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) -
          Real.exp (permanentEigenPotential E n)) /
            Real.exp (permanentEigenPotential E n) := by
      dsimp only [x]
      field_simp [hexp.ne']
    rw [hid, abs_div, abs_of_pos hexp]
    exact (div_le_self (abs_nonneg _) hexpOne).trans hadd
  have hxhalf : |x - 1| ≤ 1 / 2 := hxerr.trans hadditiveSmall
  refine ⟨hp, ?_⟩
  have hlogIdentity :
      Real.log (Matrix.permanent (allOnesMatrix n + E) /
          (n.factorial : ℝ)) - permanentEigenPotential E n = Real.log x := by
    dsimp only [x]
    rw [Real.log_div hp.ne' hexp.ne', Real.log_exp]
  rw [hlogIdentity]
  calc
    |Real.log x| ≤ 2 * |x - 1| :=
      abs_log_le_two_abs_sub_one hx hxhalf
    _ ≤ 2 *
        (permanentAdditiveApproximationConstant C₀ Cfix * s /
          (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hxerr (by norm_num)
    _ = permanentLogApproximationConstant C₀ Cfix * s /
          (n : ℝ) ^ 2 := by
      unfold permanentLogApproximationConstant
      ring

/-- The same estimate in the determinant form displayed in the paper. -/
theorem small_line_log_permanent_of_fixedTLog {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ Cfix : ℝ}
    (hn : 1024 ≤ n) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix)
    (hsmall : 32 * s ≤ (n : ℝ))
    (hexpsmall : 4 * C₀ * s ≤ (n : ℝ))
    (hfixedSmall : Cfix * s / (n : ℝ) ^ 2 ≤ 1)
    (hadditiveSmall :
      permanentAdditiveApproximationConstant C₀ Cfix * s /
          (n : ℝ) ^ 2 ≤ 1 / 2)
    (hlog : FixedTLogApproximation E s Cfix) :
    let p := Matrix.permanent (allOnesMatrix n + E) /
      (n.factorial : ℝ)
    0 < p ∧
      |Real.log p + (1 / 2 : ℝ) *
          Real.log (Matrix.det (1 - scaledPermanentGram E n))| ≤
        permanentLogApproximationConstant C₀ Cfix * s / (n : ℝ) ^ 2 := by
  dsimp only
  obtain ⟨hp, hbound⟩ := permanent_log_approximation_of_fixedTLog
    hn hE hs hC₀ hCfix hsmall hexpsmall hfixedSmall hadditiveSmall hlog
  refine ⟨hp, ?_⟩
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  have hratio : s ^ 2 / (n : ℝ) ^ 2 < 1 := by
    have hsle : s ≤ (n : ℝ) / 32 := by linarith
    have hn0 : 0 ≤ (n : ℝ) := hnR.le
    have habs : |s| ≤ (n : ℝ) / 32 := by
      rw [abs_of_nonneg hs]
      exact hsle
    have hsq : s ^ 2 ≤ ((n : ℝ) / 32) ^ 2 :=
      (sq_le_sq₀ hs (by positivity : 0 ≤ (n : ℝ) / 32)).2 hsle
    have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
    apply (div_lt_one hn2).2
    calc
      s ^ 2 ≤ ((n : ℝ) / 32) ^ 2 := hsq
      _ < (n : ℝ) ^ 2 := by nlinarith
  have hpot := permanentDeterminantPotential_eq_gramEigenvalue_sum
    hE hs hnR hratio
  rw [← hpot] at hbound
  unfold permanentDeterminantPotential at hbound
  convert hbound using 1
  all_goals ring

/-- In particular, the zero-line case has exactly zero logarithmic error;
this corollary makes the degenerate case explicit. -/
theorem small_line_log_permanent_zero_line_of_fixedTLog {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {C₀ Cfix : ℝ}
    (hn : 1024 ≤ n) (hE : SmallLineNormConditions E 0 C₀)
    (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix)
    (hlog : FixedTLogApproximation E 0 Cfix) :
    let p := Matrix.permanent (allOnesMatrix n + E) /
      (n.factorial : ℝ)
    0 < p ∧
      Real.log p + (1 / 2 : ℝ) *
        Real.log (Matrix.det (1 - scaledPermanentGram E n)) = 0 := by
  dsimp only
  have hresult := small_line_log_permanent_of_fixedTLog
    hn hE (by norm_num) hC₀ hCfix (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hlog
  refine ⟨hresult.1, ?_⟩
  have hz :
      |Real.log (Matrix.permanent (allOnesMatrix n + E) /
          (n.factorial : ℝ)) + (1 / 2 : ℝ) *
        Real.log (Matrix.det (1 - scaledPermanentGram E n))| = 0 :=
    le_antisymm (by simpa using hresult.2) (abs_nonneg _)
  exact abs_eq_zero.mp hz

/-- The weakest uniform hypothesis needed by the eventual paper theorem:
every matrix in the prescribed small-line class has the fixed-scale
logarithmic approximation, with one constant independent of `n`, `E`, and
the chosen line bound `s`. -/
def EventualSmallLineFixedTLogApproximation
    (η : ℕ → ℝ) (C₀ Cfix : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
    SmallLineNormConditions E s C₀ → 0 ≤ s →
      s ≤ η n * (n : ℝ) → FixedTLogApproximation E s Cfix

/-- Paper-level small-line logarithmic permanent theorem with an explicit
eventual threshold.  The error constant is independent of the prescribed
rate `η`; only the threshold `n₀` depends on that rate. -/
theorem exists_threshold_small_line_log_permanent_of_eventual_fixedTLog
    (η : ℕ → ℝ) {C₀ Cfix : ℝ}
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hC₀ : 0 ≤ C₀) (hCfix : 0 ≤ Cfix)
    (hfixed : EventualSmallLineFixedTLogApproximation η C₀ Cfix) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
        SmallLineNormConditions E s C₀ → 0 ≤ s →
          s ≤ η n * (n : ℝ) →
            let p := Matrix.permanent (allOnesMatrix n + E) /
              (n.factorial : ℝ)
            0 < p ∧
              |Real.log p + (1 / 2 : ℝ) *
                  Real.log (Matrix.det (1 - scaledPermanentGram E n))| ≤
                permanentLogApproximationConstant C₀ Cfix * s /
                  (n : ℝ) ^ 2 := by
  let A : ℝ := permanentAdditiveApproximationConstant C₀ Cfix
  let M₀ : ℝ := max 1 C₀
  let Mf : ℝ := max 1 Cfix
  let MA : ℝ := max 1 A
  have hM₀pos : 0 < M₀ := by
    dsimp only [M₀]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMfpos : 0 < Mf := by
    dsimp only [Mf]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact permanentAdditiveApproximationConstant_nonneg hC₀ hCfix
  have hMApos : 0 < MA := by
    dsimp only [MA]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hη32 : ∀ᶠ n in atTop, η n < (1 / 32 : ℝ) :=
    (tendsto_order.1 hη).2 _ (by norm_num)
  have hηC₀ : ∀ᶠ n in atTop, η n < 1 / (4 * M₀) :=
    (tendsto_order.1 hη).2 _ (by positivity)
  have hηfix : ∀ᶠ n in atTop, η n < 1 / Mf :=
    (tendsto_order.1 hη).2 _ (by positivity)
  have hηadd : ∀ᶠ n in atTop, η n < 1 / (2 * MA) :=
    (tendsto_order.1 hη).2 _ (by positivity)
  have hev : ∀ᶠ n in atTop,
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
        SmallLineNormConditions E s C₀ → 0 ≤ s →
          s ≤ η n * (n : ℝ) →
            let p := Matrix.permanent (allOnesMatrix n + E) /
              (n.factorial : ℝ)
            0 < p ∧
              |Real.log p + (1 / 2 : ℝ) *
                  Real.log (Matrix.det (1 - scaledPermanentGram E n))| ≤
                permanentLogApproximationConstant C₀ Cfix * s /
                  (n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1024 : ℕ), hη0, hη32,
      hηC₀, hηfix, hηadd, hfixed] with n hn hηn0 hηn32 hηnC₀
        hηnfix hηnadd hfixedn
    intro E s hE hs hsη
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (by omega : 0 < n)
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsmall : 32 * s ≤ (n : ℝ) := by
      calc
        32 * s ≤ 32 * (η n * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsη (by norm_num)
        _ ≤ 32 * ((1 / 32 : ℝ) * (n : ℝ)) := by
          gcongr
        _ = (n : ℝ) := by ring
    have hC₀M : C₀ ≤ M₀ := by
      dsimp only [M₀]
      exact le_max_right _ _
    have hexpsmall : 4 * C₀ * s ≤ (n : ℝ) := by
      calc
        4 * C₀ * s ≤ 4 * M₀ * s := by gcongr
        _ ≤ 4 * M₀ * (η n * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsη (by positivity)
        _ ≤ 4 * M₀ * ((1 / (4 * M₀)) * (n : ℝ)) := by
          gcongr
        _ = (n : ℝ) := by field_simp [hM₀pos.ne']
    have hCfixM : Cfix ≤ Mf := by
      dsimp only [Mf]
      exact le_max_right _ _
    have hfixNumerator : Cfix * s ≤ (n : ℝ) := by
      calc
        Cfix * s ≤ Mf * s := mul_le_mul_of_nonneg_right hCfixM hs
        _ ≤ Mf * (η n * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsη hMfpos.le
        _ ≤ Mf * ((1 / Mf) * (n : ℝ)) := by gcongr
        _ = (n : ℝ) := by field_simp [hMfpos.ne']
    have hfixedSmall : Cfix * s / (n : ℝ) ^ 2 ≤ 1 := by
      apply (div_le_iff₀ (sq_pos_of_pos hnR)).2
      calc
        Cfix * s ≤ (n : ℝ) := hfixNumerator
        _ ≤ (n : ℝ) ^ 2 := by nlinarith
        _ = 1 * (n : ℝ) ^ 2 := by ring
    have hAMA : A ≤ MA := by
      dsimp only [MA]
      exact le_max_right _ _
    have haddNumerator : A * s ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      calc
        A * s ≤ MA * s := mul_le_mul_of_nonneg_right hAMA hs
        _ ≤ MA * (η n * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsη hMApos.le
        _ ≤ MA * ((1 / (2 * MA)) * (n : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (n : ℝ) := by
          field_simp [hMApos.ne']
    have hadditiveSmall : A * s / (n : ℝ) ^ 2 ≤ 1 / 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hnR)).2
      calc
        A * s ≤ (1 / 2 : ℝ) * (n : ℝ) := haddNumerator
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr hnOne)]
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 := rfl
    exact small_line_log_permanent_of_fixedTLog hn hE hs hC₀ hCfix
      hsmall hexpsmall hfixedSmall
      (by simpa only [A] using hadditiveSmall) (hfixedn E s hE hs hsη)
  rw [eventually_atTop] at hev
  exact hev

/-- The fixed-scale logarithmic constant supplied by the complete connected
prefix identity and the three quantitative tails. -/
noncomputable def connectedPrefixFixedTLogConstant (C₀ : ℝ) : ℝ :=
  positiveExcessTruncationConstant C₀ + 96 + 4 * C₀

/-- The final paper constant, now depending only on the entry bound `C₀`. -/
noncomputable def smallLinePermanentLogConstant (C₀ : ℝ) : ℝ :=
  permanentLogApproximationConstant C₀
    (connectedPrefixFixedTLogConstant C₀)

theorem connectedPrefixFixedTLogConstant_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ connectedPrefixFixedTLogConstant C₀ := by
  unfold connectedPrefixFixedTLogConstant
  have hpositive := positiveExcessTruncationConstant_nonneg C₀
  positivity

theorem smallLinePermanentLogConstant_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ smallLinePermanentLogConstant C₀ := by
  unfold smallLinePermanentLogConstant
  exact permanentLogApproximationConstant_nonneg hC₀
    (connectedPrefixFixedTLogConstant_nonneg hC₀)

/-- The universal connected-prefix identity unconditionally supplies the
weak uniform fixed-scale hypothesis for every prescribed nonnegative
sublinear line-norm envelope.  This remains valid when the envelope is
identically zero. -/
theorem eventualSmallLineFixedTLogApproximation
    (η : ℕ → ℝ) {C₀ : ℝ}
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0)) (hC₀ : 0 ≤ C₀) :
    EventualSmallLineFixedTLogApproximation η C₀
      (connectedPrefixFixedTLogConstant C₀) := by
  let sTop : ℕ → ℝ := fun n ↦ η n * (n : ℝ)
  have hsTop0 : ∀ᶠ n in atTop, 0 ≤ sTop n := by
    filter_upwards [hη0] with n hηn
    exact mul_nonneg hηn (by positivity)
  have hsTopSublinear : Tendsto
      (fun n : ℕ ↦ sTop n / (n : ℝ)) atTop (𝓝 0) := by
    apply hη.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [sTop]
    field_simp [hnR.ne']
  have hvalid := eventually_valid_standardTruncationParameters
    sTop hsTop0 hsTopSublinear
  have hthreshold := eventually_const_mul_standardTruncationOrder_cube_le
    (72 * max 1 C₀) (by positivity)
  filter_upwards [hvalid, hthreshold] with n hpTop hthresholdn
  intro E s hE hs hsTop
  have hp : ValidTruncationParameters n s (standardTruncationOrder n) :=
    hpTop.mono_s hs hsTop
  have hdecomp :
      FixedTErrorDecomposition E (standardTruncationOrder n) :=
    fixedTErrorDecomposition hp hE
  exact fixedTLogApproximation_of_errorDecomposition
    hp hE hC₀ hthresholdn hdecomp

/-- The unconditional small-line logarithmic permanent theorem in the exact
determinant form of the paper.  The constant depends only on `C₀`; the
threshold may depend on the prescribed rate `η`. -/
theorem exists_threshold_small_line_log_permanent
    (η : ℕ → ℝ) {C₀ : ℝ}
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto η atTop (𝓝 0)) (hC₀ : 0 ≤ C₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (E : Matrix (Fin n) (Fin n) ℝ) (s : ℝ),
        SmallLineNormConditions E s C₀ → 0 ≤ s →
          s ≤ η n * (n : ℝ) →
            let p := Matrix.permanent (allOnesMatrix n + E) /
              (n.factorial : ℝ)
            0 < p ∧
              |Real.log p + (1 / 2 : ℝ) *
                  Real.log (Matrix.det (1 - scaledPermanentGram E n))| ≤
                smallLinePermanentLogConstant C₀ * s / (n : ℝ) ^ 2 := by
  simpa only [smallLinePermanentLogConstant] using
    exists_threshold_small_line_log_permanent_of_eventual_fixedTLog
      η hη0 hη hC₀ (connectedPrefixFixedTLogConstant_nonneg hC₀)
        (eventualSmallLineFixedTLogApproximation η hη0 hη hC₀)

end LatinRectangles
