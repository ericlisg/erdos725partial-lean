import LatinRectangles.MatchingExponential

/-!
# Finite truncation parameters

This file packages the numerical conditions on the truncation order used
in the cluster expansion.  It deliberately contains no asymptotic choice:
all hypotheses are finite inequalities that downstream estimates can use
without unfolding an eventual-quantifier argument.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The paper's dimensionless positive-excess ratio `q = 4 e s / n`. -/
noncomputable def truncationRatio (n : ℕ) (s : ℝ) : ℝ :=
  4 * Real.exp 1 * s / (n : ℝ)

/-- A finite admissible choice of cluster truncation order. -/
structure ValidTruncationParameters (n : ℕ) (s : ℝ) (R : ℕ) : Prop where
  n_ge_two : 2 ≤ n
  s_nonneg : 0 ≤ s
  R_ge_three : 3 ≤ R
  ratio_le_quarter : truncationRatio n s ≤ (1 / 4 : ℝ)
  ratio_pow_le : (truncationRatio n s) ^ R ≤ ((n : ℝ)⁻¹) ^ 4
  R_pow_nine_le : R ^ 9 ≤ n

namespace ValidTruncationParameters

theorem n_pos {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) : 0 < n := by
  exact lt_of_lt_of_le (by norm_num) h.n_ge_two

theorem n_real_pos {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) : (0 : ℝ) < n := by
  exact_mod_cast h.n_pos

theorem ratio_nonneg {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) :
    0 ≤ truncationRatio n s := by
  unfold truncationRatio
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) h.s_nonneg)
    (by positivity)

/-- Admissibility is preserved when the line-norm parameter is decreased.
This lets one choose a single cutoff at the top of a uniform range and reuse
it for every smaller residual matrix. -/
theorem mono_s {n R : ℕ} {s s' : ℝ}
    (h : ValidTruncationParameters n s R) (hs' : 0 ≤ s') (hss : s' ≤ s) :
    ValidTruncationParameters n s' R := by
  have hn := h.n_real_pos
  have hratio : truncationRatio n s' ≤ truncationRatio n s := by
    unfold truncationRatio
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hss
        (mul_nonneg (by norm_num) (Real.exp_pos 1).le)) hn.le
  have hratio0 : 0 ≤ truncationRatio n s' := by
    unfold truncationRatio
    positivity
  refine
    { n_ge_two := h.n_ge_two
      s_nonneg := hs'
      R_ge_three := h.R_ge_three
      ratio_le_quarter := hratio.trans h.ratio_le_quarter
      ratio_pow_le := ?_
      R_pow_nine_le := h.R_pow_nine_le }
  exact (pow_le_pow_left₀ hratio0 hratio R).trans h.ratio_pow_le

/-- The ratio hypothesis is stronger than the `32 s ≤ n` condition used
by the analytic fixed-`t` cluster formula. -/
theorem thirtyTwo_mul_s_le_n {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) :
    32 * s ≤ (n : ℝ) := by
  have hn := h.n_real_pos
  have hratio := (div_le_iff₀ hn).mp h.ratio_le_quarter
  have he : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hes : 2 * s ≤ Real.exp 1 * s :=
    mul_le_mul_of_nonneg_right he h.s_nonneg
  unfold truncationRatio at hratio
  nlinarith

theorem R_pos {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) : 0 < R := by
  exact lt_of_lt_of_le (by norm_num) h.R_ge_three

theorem R_le_n {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) : R ≤ n := by
  have hpow : R ≤ R ^ 9 := by
    calc
      R = R ^ 1 := by simp
      _ ≤ R ^ 9 := pow_le_pow_right'
        (le_trans (by norm_num) h.R_ge_three) (by norm_num)
  exact hpow.trans h.R_pow_nine_le

/-- The stronger finite cutoff condition immediately supplies the paper's
original seventh-power condition. -/
theorem R_pow_seven_le {n R : ℕ} {s : ℝ}
    (h : ValidTruncationParameters n s R) : R ^ 7 ≤ n := by
  have hp : R ^ 7 ≤ R ^ 9 := pow_le_pow_right'
    (le_trans (by norm_num) h.R_ge_three) (by norm_num)
  exact hp.trans h.R_pow_nine_le

/-- Reciprocal scale bound on the upper Gamma event `t ≥ n/2`. -/
theorem inv_le_two_div_n {n R : ℕ} {s t : ℝ}
    (h : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    t⁻¹ ≤ 2 / (n : ℝ) := by
  have hn := h.n_real_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h.n_ge_two
  have ht0 : (0 : ℝ) < t := by nlinarith
  apply (inv_le_iff_one_le_mul₀ ht0).2
  rw [show (2 / (n : ℝ)) * t = (2 * t) / (n : ℝ) by ring]
  exact (le_div_iff₀ hn).2 (by nlinarith)

theorem t_pos {n R : ℕ} {s t : ℝ}
    (h : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) : 0 < t := by
  have hn := h.n_real_pos
  nlinarith

/-- The geometric matching-cluster ratio is at most one half throughout
the upper Gamma event. -/
theorem matching_ratio_le_half {n R : ℕ} {s t : ℝ}
    (h : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    6 * |t⁻¹| * s ≤ (1 / 2 : ℝ) := by
  have hn := h.n_real_pos
  have ht0 := h.t_pos ht
  have hinv := h.inv_le_two_div_n ht
  rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  calc
    6 * t⁻¹ * s ≤ 6 * (2 / (n : ℝ)) * s := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by norm_num)) h.s_nonneg
    _ = (12 * s) / (n : ℝ) := by ring
    _ ≤ 1 / 2 := by
      apply (div_le_iff₀ hn).2
      nlinarith [h.thirtyTwo_mul_s_le_n]

/-- Comparison of the matching-cluster ratio with the paper's ratio `q`.
The factor `3/e` records the difference between the constants six and
four in the two majorants. -/
theorem matching_ratio_le_three_div_exp_mul_ratio {n R : ℕ} {s t : ℝ}
    (h : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    6 * |t⁻¹| * s ≤
      (3 / Real.exp 1) * truncationRatio n s := by
  have hn := h.n_real_pos
  have ht0 := h.t_pos ht
  have hinv := h.inv_le_two_div_n ht
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  calc
    6 * t⁻¹ * s ≤ 6 * (2 / (n : ℝ)) * s := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by norm_num)) h.s_nonneg
    _ = (3 / Real.exp 1) * truncationRatio n s := by
      unfold truncationRatio
      field_simp
      ring

/-- Direct geometric tail bound at the admissible truncation order. -/
theorem matchingClusterSeries_tail_le {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀)
    (ht : (n : ℝ) / 2 ≤ t) :
    |∑' k : ℕ,
        t⁻¹ ^ (R + k + 1) * matchingClusterCoefficient E (R + k + 1)| ≤
      6 * (|t⁻¹| * (n : ℝ) * s) * (6 * |t⁻¹| * s) ^ R := by
  exact abs_matchingClusterSeries_tail_le hE hp.s_nonneg t⁻¹
    (hp.matching_ratio_le_half ht) R

/-- Tail bound with the defining `q^R ≤ n⁻⁴` condition substituted.
This is often the more convenient finite form for subsequent error
bookkeeping. -/
theorem matchingClusterSeries_tail_le_ratio_pow {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀)
    (ht : (n : ℝ) / 2 ≤ t) :
    |∑' k : ℕ,
        t⁻¹ ^ (R + k + 1) * matchingClusterCoefficient E (R + k + 1)| ≤
      12 * s * (3 / Real.exp 1) ^ R * ((n : ℝ)⁻¹) ^ 4 := by
  have htail := hp.matchingClusterSeries_tail_le hE ht
  have ht0 := hp.t_pos ht
  have hinv := hp.inv_le_two_div_n ht
  have hfront : 6 * (|t⁻¹| * (n : ℝ) * s) ≤ 12 * s := by
    rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hn0 : (0 : ℝ) ≤ n := hp.n_real_pos.le
    calc
      6 * (t⁻¹ * (n : ℝ) * s) ≤
          6 * ((2 / (n : ℝ)) * (n : ℝ) * s) := by
            gcongr
            exact hp.s_nonneg
      _ = 12 * s := by
        field_simp [ne_of_gt hp.n_real_pos]
        ring
  have hbase := hp.matching_ratio_le_three_div_exp_mul_ratio ht
  have hpow : (6 * |t⁻¹| * s) ^ R ≤
      ((3 / Real.exp 1) * truncationRatio n s) ^ R := by
    exact pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hp.s_nonneg)
      hbase R
  calc
    |∑' k : ℕ,
        t⁻¹ ^ (R + k + 1) * matchingClusterCoefficient E (R + k + 1)| ≤
        6 * (|t⁻¹| * (n : ℝ) * s) * (6 * |t⁻¹| * s) ^ R := htail
    _ ≤ 12 * s * (((3 / Real.exp 1) * truncationRatio n s) ^ R) := by
      exact mul_le_mul hfront hpow
        (pow_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hp.s_nonneg) R)
        (mul_nonneg (by norm_num) hp.s_nonneg)
    _ = 12 * s * (3 / Real.exp 1) ^ R *
        (truncationRatio n s) ^ R := by rw [mul_pow]; ring
    _ ≤ 12 * s * (3 / Real.exp 1) ^ R * ((n : ℝ)⁻¹) ^ 4 := by
      exact mul_le_mul_of_nonneg_left hp.ratio_pow_le
        (mul_nonneg (mul_nonneg (by norm_num) hp.s_nonneg)
          (pow_nonneg (by positivity) R))

end ValidTruncationParameters

end LatinRectangles
