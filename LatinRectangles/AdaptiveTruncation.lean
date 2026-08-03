import LatinRectangles.TruncationParameters
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The paper's literal adaptive truncation order

This module records the cutoff from `Rtr-def` itself.  It complements the
binary-logarithmic surrogate used elsewhere in the formalization.
-/

open scoped BigOperators
open Filter Asymptotics

namespace LatinRectangles

/-- `max {3, ceil (4 log n / log (1/q))}`, with
`q = 4 e s / n`, exactly as in the paper. -/
noncomputable def adaptiveTruncationOrder (n : ℕ) (s : ℝ) : ℕ :=
  max 3 ⌈(4 * Real.log (n : ℝ)) /
    Real.log ((truncationRatio n s)⁻¹)⌉₊

theorem adaptiveTruncationOrder_ge_three (n : ℕ) (s : ℝ) :
    3 ≤ adaptiveTruncationOrder n s := by
  exact le_max_left _ _

private theorem log_inv_truncationRatio_pos {n : ℕ} {s : ℝ}
    (hq0 : 0 < truncationRatio n s)
    (hq : truncationRatio n s ≤ 1 / 4) :
    0 < Real.log ((truncationRatio n s)⁻¹) := by
  apply Real.log_pos
  rw [one_lt_inv₀ hq0]
  exact hq.trans_lt (by norm_num)

/-- The adaptive order dominates the real logarithmic threshold inside its
ceiling. -/
theorem adaptiveTruncationOrder_threshold_le {n : ℕ} {s : ℝ}
    (hn : 1 ≤ n) (hs : 0 ≤ s)
    (_hq : truncationRatio n s ≤ 1 / 4) :
    (4 * Real.log (n : ℝ)) /
        Real.log ((truncationRatio n s)⁻¹) ≤
      (adaptiveTruncationOrder n s : ℝ) := by
  by_cases hqzero : truncationRatio n s = 0
  · simp [adaptiveTruncationOrder, hqzero]
  · have hqnonneg : 0 ≤ truncationRatio n s := by
      unfold truncationRatio
      positivity
    have hqpos : 0 < truncationRatio n s :=
      lt_of_le_of_ne hqnonneg (Ne.symm hqzero)
    calc
      (4 * Real.log (n : ℝ)) /
          Real.log ((truncationRatio n s)⁻¹) ≤
        (⌈(4 * Real.log (n : ℝ)) /
          Real.log ((truncationRatio n s)⁻¹)⌉₊ : ℕ) :=
            Nat.le_ceil _
      _ ≤ (adaptiveTruncationOrder n s : ℕ) := by
        norm_cast
        exact le_max_right 3 _

/-- The first numerical property in `Rtr-properties`. -/
theorem adaptiveTruncationOrder_ratio_le_quarter {n : ℕ} {s : ℝ}
    (hq : truncationRatio n s ≤ 1 / 4) :
    truncationRatio n s ≤ 1 / 4 := hq

/-- The ceiling and `q ≤ 1/4` give the paper's explicit logarithmic upper
bound for the literal adaptive order. -/
theorem adaptiveTruncationOrder_le_log_bound {n : ℕ} {s : ℝ}
    (hn : 1 ≤ n) (hs : 0 ≤ s)
    (hq : truncationRatio n s ≤ 1 / 4) :
    (adaptiveTruncationOrder n s : ℝ) ≤
      3 + 4 * Real.log (n : ℝ) / Real.log 4 := by
  have hnlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  by_cases hqzero : truncationRatio n s = 0
  · simp only [adaptiveTruncationOrder, hqzero, inv_zero, Real.log_zero,
      div_zero, Nat.ceil_zero, max_eq_left (by norm_num : 0 ≤ 3), Nat.cast_ofNat]
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) hnlog) hlog4.le)
  · have hqnonneg : 0 ≤ truncationRatio n s := by
      unfold truncationRatio
      positivity
    have hqpos : 0 < truncationRatio n s :=
      lt_of_le_of_ne hqnonneg (Ne.symm hqzero)
    have hinv : (4 : ℝ) ≤ (truncationRatio n s)⁻¹ := by
      simpa using
        (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) hqpos).2 hq
    have hlog : Real.log 4 ≤ Real.log ((truncationRatio n s)⁻¹) :=
      Real.log_le_log (by norm_num) hinv
    have hden := log_inv_truncationRatio_pos hqpos hq
    let x : ℝ := (4 * Real.log (n : ℝ)) /
      Real.log ((truncationRatio n s)⁻¹)
    let y : ℝ := 4 * Real.log (n : ℝ) / Real.log 4
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hxy : x ≤ y := by
      dsimp [x, y]
      exact div_le_div_of_nonneg_left (by positivity) hlog4 hlog
    have hy0 : 0 ≤ y := hx0.trans hxy
    have hceil : (⌈x⌉₊ : ℝ) ≤ y + 1 := by
      nlinarith [Nat.ceil_lt_add_one hx0]
    change ((max 3 ⌈x⌉₊ : ℕ) : ℝ) ≤ 3 + y
    rw [Nat.cast_max]
    apply max_le
    · exact le_add_of_nonneg_right hy0
    · linarith

/-- The defining ceiling forces the required fourth inverse power, including
the degenerate `q=0` case. -/
theorem adaptiveTruncationOrder_ratio_pow_le {n : ℕ} {s : ℝ}
    (hn : 1 ≤ n) (hs : 0 ≤ s)
    (hq : truncationRatio n s ≤ 1 / 4) :
    (truncationRatio n s) ^ adaptiveTruncationOrder n s ≤
      ((n : ℝ)⁻¹) ^ 4 := by
  let q := truncationRatio n s
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  by_cases hqzero : q = 0
  · have hR : 0 < adaptiveTruncationOrder n s :=
      lt_of_lt_of_le (by norm_num) (adaptiveTruncationOrder_ge_three n s)
    simp [q, hqzero, Nat.ne_of_gt hR]
  · have hqnonneg : 0 ≤ q := by
      dsimp [q]
      unfold truncationRatio
      positivity
    have hqpos : 0 < q := lt_of_le_of_ne hqnonneg (Ne.symm hqzero)
    have hden : 0 < Real.log q⁻¹ :=
      log_inv_truncationRatio_pos hqpos hq
    have hthreshold := adaptiveTruncationOrder_threshold_le hn hs hq
    change 4 * Real.log (n : ℝ) / Real.log q⁻¹ ≤
      (adaptiveTruncationOrder n s : ℝ) at hthreshold
    have hmul : 4 * Real.log (n : ℝ) ≤
        (adaptiveTruncationOrder n s : ℝ) * Real.log q⁻¹ :=
      (div_le_iff₀ hden).mp hthreshold
    have hlogq : Real.log q⁻¹ = -Real.log q := Real.log_inv q
    have hexponent : (adaptiveTruncationOrder n s : ℝ) * Real.log q ≤
        -(4 * Real.log (n : ℝ)) := by
      rw [hlogq] at hmul
      linarith
    calc
      q ^ adaptiveTruncationOrder n s =
          Real.exp ((adaptiveTruncationOrder n s : ℝ) * Real.log q) := by
        rw [Real.exp_nat_mul, Real.exp_log hqpos]
      _ ≤ Real.exp (-(4 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr hexponent
      _ = ((n : ℝ)⁻¹) ^ 4 := by
        rw [show -(4 * Real.log (n : ℝ)) =
            -((4 : ℕ) * Real.log (n : ℝ)) by norm_num,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnR]
        simp [inv_pow]

/-- Uniformly over every admissible sequence `s(n)`, the literal adaptive
order is `O(log n)`.  The displayed constant is independent of `s`. -/
theorem adaptiveTruncationOrder_isBigO_log (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hq : ∀ᶠ n in atTop, truncationRatio n (s n) ≤ 1 / 4) :
    (fun n => (adaptiveTruncationOrder n (s n) : ℝ)) =O[atTop]
      (fun n => Real.log (n : ℝ)) := by
  let C : ℝ := 3 / Real.log 2 + 4 / Real.log 4
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hs, hq, eventually_ge_atTop 2] with n hsn hqn hn
  have hn1 : 1 ≤ n := hn.trans' (by norm_num)
  have hlogn0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hone : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2pos).2 (by simpa using hlog2le)
  have hfinite := adaptiveTruncationOrder_le_log_bound hn1 hsn hqn
  have hR0 : 0 ≤ (adaptiveTruncationOrder n (s n) : ℝ) := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hR0, abs_of_nonneg hlogn0]
  calc
    (adaptiveTruncationOrder n (s n) : ℝ) ≤
        3 + 4 * Real.log (n : ℝ) / Real.log 4 := hfinite
    _ ≤ 3 * (Real.log (n : ℝ) / Real.log 2) +
        4 * Real.log (n : ℝ) / Real.log 4 := by nlinarith
    _ = C * Real.log (n : ℝ) := by
      dsimp [C]
      field_simp

/-- The second growth conclusion following `Rtr-properties`: under the
eventual paper envelope `q ≤ 1/4`, the seventh power of the adaptive order is
still negligible compared with `n`. -/
theorem tendsto_adaptiveTruncationOrder_pow_seven_div (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hq : ∀ᶠ n in atTop, truncationRatio n (s n) ≤ 1 / 4) :
    Tendsto (fun n =>
      (adaptiveTruncationOrder n (s n) : ℝ) ^ 7 / (n : ℝ))
      atTop (nhds 0) := by
  have hR := (adaptiveTruncationOrder_isBigO_log s hs hq).pow 7
  have hlog :
      (fun n : ℕ => Real.log (n : ℝ) ^ 7) =o[atTop]
        (fun n : ℕ => (n : ℝ)) := by
    simpa only [Function.comp_apply, id_eq] using
      (Real.isLittleO_pow_log_id_atTop (n := 7)).comp_tendsto
        (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  exact (hR.trans_isLittleO hlog).tendsto_div_nhds_zero

end LatinRectangles
