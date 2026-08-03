import LatinRectangles.Normalization
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Comparison with the Wormald-slide normalization

This file formalizes the exact comparison proposition following the main
theorem of the paper.  The auxiliary normalized falling factorial makes the
cancellation of the large powers of `n` explicit.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The falling factorial divided by its ambient power. -/
noncomputable def normalizedFallingFactor (n k : ℕ) : ℝ :=
  fallingReal n k / (n : ℝ) ^ k

/-- The normalization attributed to Leckey--Liebenau--Wormald in Wormald's
public slides.  The equivalent displayed falling-factorial formula is proved
below. -/
noncomputable def wormaldLLWNormalization (k n : ℕ) : ℝ :=
  ((n.factorial : ℕ) : ℝ) ^ k *
      normalizedFallingFactor n k ^ (2 * n) /
    (Real.exp ((k : ℝ) / 2) *
      normalizedFallingFactor (n ^ 2) (k * n))

theorem normalizedFallingFactor_pos {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) :
    0 < normalizedFallingFactor n k := by
  have hfall : 0 < fallingReal n k := by
    rw [fallingReal]
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast Nat.sub_pos_of_lt
      (lt_of_lt_of_le (Finset.mem_range.mp hj) hkn)
  unfold normalizedFallingFactor
  positivity

/-- The definition above is exactly
`(n!)^k (n)_k^(2n) / (exp(k/2) (n²)_(kn))`. -/
theorem wormaldLLWNormalization_eq_paperFormula {n k : ℕ}
    (hn : 0 < n) :
    wormaldLLWNormalization k n =
      ((n.factorial : ℕ) : ℝ) ^ k * fallingReal n k ^ (2 * n) /
        (Real.exp ((k : ℝ) / 2) * fallingReal (n ^ 2) (k * n)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold wormaldLLWNormalization normalizedFallingFactor
  rw [div_pow]
  have hpow : ((n ^ 2 : ℕ) : ℝ) ^ (k * n) =
      (n : ℝ) ^ (2 * n * k) := by
    calc
      ((n ^ 2 : ℕ) : ℝ) ^ (k * n) =
          ((n : ℝ) ^ 2) ^ (k * n) := by norm_num [Nat.cast_pow]
      _ = (n : ℝ) ^ (2 * (k * n)) := by rw [← pow_mul]
      _ = (n : ℝ) ^ (2 * n * k) := by
        exact congrArg (fun e : ℕ ↦ (n : ℝ) ^ e)
          (by ac_rfl : 2 * (k * n) = 2 * n * k)
  rw [hpow]
  have hexp : (2 * n) * k = 2 * n * k := by omega
  rw [hexp]
  field_simp [hnR]
  ring

theorem wormaldLLWNormalization_pos {n k : ℕ} (hkn : k < n) :
    0 < wormaldLLWNormalization k n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hsmall := normalizedFallingFactor_pos hn hkn.le
  have hlarge : 0 < normalizedFallingFactor (n ^ 2) (k * n) := by
    apply normalizedFallingFactor_pos
    · positivity
    · nlinarith
  unfold wormaldLLWNormalization
  positivity

/-- The logarithm of a normalized falling factorial is the finite sum of
the elementary logarithms used in the paper. -/
theorem log_normalizedFallingFactor_eq_sum {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) :
    Real.log (normalizedFallingFactor n k) =
      ∑ j ∈ Finset.range k, Real.log (1 - (j : ℝ) / n) := by
  rw [normalizedFallingFactor, ← falling_ratio_product hn hkn]
  rw [Real.log_prod]
  intro j hj
  have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjnR : (j : ℝ) < n := by exact_mod_cast hjn
  exact (sub_pos.mpr ((div_lt_one hnR).2 hjnR)).ne'

theorem sum_ambient_div_sub_eq_harmonic {n k : ℕ} (hkn : k < n) :
    (∑ j ∈ Finset.range k, (n : ℝ) / (n - j : ℕ)) =
      (n : ℝ) * (harmonicReal n - harmonicReal (n - k)) := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  rw [← reciprocalTail_eq_harmonic_sub hkn.le]
  simp [reciprocalTail, one_div]

/-- Exact comparison with the refined normalization, equation
`LLW-exact-comparison` in the paper. -/
theorem log_wormaldLLW_div_refinedNormalization {n k : ℕ}
    (hkn : k < n) :
    Real.log (wormaldLLWNormalization k n /
        refinedNormalization k n) =
      (n : ℝ) *
          (∑ j ∈ Finset.range k, Real.log (1 - (j : ℝ) / n)) -
        (∑ r ∈ Finset.range (k * n),
          Real.log (1 - (r : ℝ) / (n : ℝ) ^ 2)) -
        (1 / 2 : ℝ) *
          ∑ j ∈ Finset.range k, (n : ℝ) / (n - j : ℕ) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hkn2 : k * n ≤ n ^ 2 := by nlinarith
  have hsmall := normalizedFallingFactor_pos hn hkn.le
  have hlarge := normalizedFallingFactor_pos (n := n ^ 2)
    (k := k * n) (by positivity) hkn2
  have hfact : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) ^ k := by
    positivity
  rw [Real.log_div (wormaldLLWNormalization_pos hkn).ne'
    (refinedNormalization_pos hkn).ne']
  unfold wormaldLLWNormalization refinedNormalization
  rw [show fallingReal n k / (n : ℝ) ^ k =
      normalizedFallingFactor n k by rfl]
  rw [Real.log_div
      (mul_ne_zero hfact.ne' (pow_ne_zero _ hsmall.ne'))
      (mul_ne_zero (Real.exp_ne_zero _) hlarge.ne'),
    Real.log_mul hfact.ne' (pow_ne_zero _ hsmall.ne'),
    Real.log_mul (Real.exp_ne_zero _) hlarge.ne',
    Real.log_exp,
    Real.log_mul
      (mul_ne_zero hfact.ne' (pow_ne_zero _ hsmall.ne'))
      (Real.exp_ne_zero _),
    Real.log_mul hfact.ne' (pow_ne_zero _ hsmall.ne'),
    Real.log_exp]
  simp_rw [Real.log_pow]
  rw [log_normalizedFallingFactor_eq_sum hn hkn.le,
    log_normalizedFallingFactor_eq_sum (n := n ^ 2) (k := k * n)
      (by positivity) hkn2,
    sum_ambient_div_sub_eq_harmonic hkn]
  norm_num [Nat.cast_pow]
  ring

/-- Cubic Taylor remainder for the real logarithm, in the precise form used
for the fixed-height comparison. -/
theorem abs_log_one_sub_cubic_remainder_le {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |Real.log (1 - q) + q + q ^ 2 / 2 + q ^ 3 / 3| ≤
      q ^ 4 / (4 * (1 - q)) := by
  have h := Complex.norm_log_sub_logTaylor_le 3
    (z := -(q : ℂ)) (by simpa [abs_of_nonneg hq0] using hq1)
  have hpos : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hident :
      Complex.log (1 + -(q : ℂ)) - Complex.logTaylor 4 (-(q : ℂ)) =
        ((Real.log (1 - q) + q + q ^ 2 / 2 + q ^ 3 / 3 : ℝ) : ℂ) := by
    rw [show 1 + -(q : ℂ) = ((1 - q : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_log hpos]
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hident] at h
  have hden : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  change ‖((Real.log (1 - q) + q + q ^ 2 / 2 + q ^ 3 / 3 : ℝ) : ℂ)‖ ≤ _ at h
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hq0] at h
  norm_num at h
  convert h using 1
  field_simp [hden]

/-- The named logarithmic remainder used to state the exact finite
decomposition behind the fixed-height estimate. -/
noncomputable def logCubicRemainder (q : ℝ) : ℝ :=
  Real.log (1 - q) + q + q ^ 2 / 2 + q ^ 3 / 3

theorem log_one_sub_eq_cubic_add_remainder (q : ℝ) :
    Real.log (1 - q) =
      -q - q ^ 2 / 2 - q ^ 3 / 3 + logCubicRemainder q := by
  unfold logCubicRemainder
  ring

noncomputable def inverseQuadraticRemainder (q : ℝ) : ℝ :=
  1 / (1 - q) - (1 + q + q ^ 2)

theorem one_div_one_sub_eq_quadratic_add_remainder (q : ℝ) :
    1 / (1 - q) =
      1 + q + q ^ 2 + inverseQuadraticRemainder q := by
  unfold inverseQuadraticRemainder
  ring

private theorem sum_log_one_sub_eq_cubic_add_remainder
    {I : Type} (s : Finset I) (q : I → ℝ) :
    (∑ i ∈ s, Real.log (1 - q i)) =
      -(∑ i ∈ s, q i) - (∑ i ∈ s, (q i) ^ 2) / 2 -
        (∑ i ∈ s, (q i) ^ 3) / 3 +
          ∑ i ∈ s, logCubicRemainder (q i) := by
  simp_rw [log_one_sub_eq_cubic_add_remainder]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp only [Finset.sum_div]

private theorem sum_one_div_one_sub_eq_quadratic_add_remainder
    {I : Type} (s : Finset I) (q : I → ℝ) :
    (∑ i ∈ s, 1 / (1 - q i)) =
      s.card + (∑ i ∈ s, q i) + (∑ i ∈ s, (q i) ^ 2) +
        ∑ i ∈ s, inverseQuadraticRemainder (q i) := by
  simp_rw [one_div_one_sub_eq_quadratic_add_remainder]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem sum_range_cast_one (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ)) =
      (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem sum_range_cast_sq (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ) ^ 2) =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem sum_range_cast_cube (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ) ^ 3) =
      ((M : ℝ) * ((M : ℝ) - 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

theorem ambient_div_sub_eq_one_div_one_sub {n j : ℕ} (hj : j < n) :
    (n : ℝ) / (n - j : ℕ) = 1 / (1 - (j : ℝ) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hj).ne'
  have hdNat : 0 < n - j := Nat.sub_pos_of_lt hj
  have hd : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  rw [Nat.cast_sub hj.le]
  field_simp [hn, hd]

/-- Exact finite remainder identity after extracting the two coefficients
displayed in the fixed-height expansion. -/
theorem log_wormaldLLW_div_refined_asymptotic_remainder_identity
    {n k : ℕ} (hkn : k < n) :
    Real.log (wormaldLLWNormalization k n / refinedNormalization k n) +
        (k : ℝ) / (3 * n) +
        ((k : ℝ) * (k + 1)) / (12 * (n : ℝ) ^ 2) =
      (n : ℝ) *
          (∑ j ∈ Finset.range k,
            logCubicRemainder ((j : ℝ) / n)) -
        (∑ r ∈ Finset.range (k * n),
          logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)) -
        (1 / 2 : ℝ) *
          (∑ j ∈ Finset.range k,
            inverseQuadraticRemainder ((j : ℝ) / n)) +
        ((k : ℝ) / (12 * (n : ℝ) ^ 3) -
          (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) +
          (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4)) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [log_wormaldLLW_div_refinedNormalization hkn]
  have hambient :
      (∑ j ∈ Finset.range k, (n : ℝ) / (n - j : ℕ)) =
        ∑ j ∈ Finset.range k, 1 / (1 - (j : ℝ) / n) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ambient_div_sub_eq_one_div_one_sub
      (lt_trans (Finset.mem_range.mp hj) hkn)
  rw [hambient,
    sum_log_one_sub_eq_cubic_add_remainder (Finset.range k)
      (fun j ↦ (j : ℝ) / n),
    sum_log_one_sub_eq_cubic_add_remainder (Finset.range (k * n))
      (fun r ↦ (r : ℝ) / (n : ℝ) ^ 2),
    sum_one_div_one_sub_eq_quadratic_add_remainder (Finset.range k)
      (fun j ↦ (j : ℝ) / n)]
  simp only [Finset.card_range]
  simp_rw [div_pow]
  simp_rw [← Finset.sum_div]
  rw [sum_range_cast_one k, sum_range_cast_sq k, sum_range_cast_cube k,
    sum_range_cast_one (k * n), sum_range_cast_sq (k * n),
    sum_range_cast_cube (k * n)]
  norm_num [Nat.cast_mul, Nat.cast_pow]
  field_simp [hnR]
  ring

theorem abs_logCubicRemainder_le_half_pow {q : ℝ}
    (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    |logCubicRemainder q| ≤ q ^ 4 / 2 := by
  have hq1 : q < 1 := lt_of_le_of_lt hqhalf (by norm_num)
  have hbase := abs_log_one_sub_cubic_remainder_le hq0 hq1
  change |logCubicRemainder q| ≤ _
  calc
    |logCubicRemainder q| ≤ q ^ 4 / (4 * (1 - q)) := hbase
    _ ≤ q ^ 4 / 2 := by
      have hpos : 0 < 1 - q := by linarith
      have hden : 0 < 4 * (1 - q) := by positivity
      rw [div_le_iff₀ hden]
      have hfac : 1 ≤ 2 * (1 - q) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ q ^ 4)]

theorem inverseQuadraticRemainder_eq {q : ℝ} (hq : q ≠ 1) :
    inverseQuadraticRemainder q = q ^ 3 / (1 - q) := by
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold inverseQuadraticRemainder
  field_simp [hd]
  ring

theorem abs_inverseQuadraticRemainder_le_two_mul_cube {q : ℝ}
    (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    |inverseQuadraticRemainder q| ≤ 2 * q ^ 3 := by
  have hq1 : q ≠ 1 := by linarith
  rw [inverseQuadraticRemainder_eq hq1]
  have hden : 0 < 1 - q := by linarith
  rw [abs_of_nonneg (div_nonneg (by positivity) hden.le)]
  rw [div_le_iff₀ hden]
  have hfac : 1 ≤ 2 * (1 - q) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ q ^ 3)]

/-- A consolidated, fully explicit `O_k(n⁻³)` remainder for the fixed-height
comparison.  The deliberately simple polynomial constant depends only on
`k`, exactly as required by the paper's `O_k` notation. -/
theorem abs_log_wormaldLLW_div_refined_fixedHeight_remainder_le
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) (hhalf : 2 * k ≤ n) :
    |Real.log (wormaldLLWNormalization k n / refinedNormalization k n) +
        (k : ℝ) / (3 * n) +
        ((k : ℝ) * (k + 1)) / (12 * (n : ℝ) ^ 2)| ≤
      (2 * (k : ℝ) ^ 5 + (k : ℝ) ^ 4 + (k : ℝ) ^ 3 +
          (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := (n : ℝ) *
    ∑ j ∈ Finset.range k, logCubicRemainder ((j : ℝ) / n)
  let B : ℝ := ∑ r ∈ Finset.range (k * n),
    logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)
  let C : ℝ := (1 / 2 : ℝ) *
    ∑ j ∈ Finset.range k, inverseQuadraticRemainder ((j : ℝ) / n)
  let T : ℝ := (k : ℝ) / (12 * (n : ℝ) ^ 3) -
    (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) +
    (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4)
  have hkhalf : (k : ℝ) / n ≤ 1 / 2 := by
    apply (div_le_iff₀ hnR).2
    have hhalfR : 2 * (k : ℝ) ≤ n := by exact_mod_cast hhalf
    linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hjbound : ∀ j ∈ Finset.range k,
      |logCubicRemainder ((j : ℝ) / n)| ≤
        (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by
    intro j hj
    have hjk : j ≤ k := (Finset.mem_range.mp hj).le
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have hjle : (j : ℝ) / n ≤ (k : ℝ) / n := by gcongr
    have hrem := abs_logCubicRemainder_le_half_pow hj0
      (hjle.trans hkhalf)
    calc
      |logCubicRemainder ((j : ℝ) / n)| ≤
          ((j : ℝ) / n) ^ 4 / 2 := hrem
      _ ≤ ((k : ℝ) / n) ^ 4 / 2 := by gcongr
      _ = (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by ring
  have hjsum :
      |∑ j ∈ Finset.range k,
          logCubicRemainder ((j : ℝ) / n)| ≤
        (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 4) := by
    calc
      |∑ j ∈ Finset.range k,
          logCubicRemainder ((j : ℝ) / n)| ≤
          ∑ j ∈ Finset.range k,
            |logCubicRemainder ((j : ℝ) / n)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k,
          (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by
        exact Finset.sum_le_sum fun j hj ↦ hjbound j hj
      _ = (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 4) := by
        simp
        ring
  have hA : |A| ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by
    dsimp only [A]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
    calc
      (n : ℝ) *
          |∑ j ∈ Finset.range k,
            logCubicRemainder ((j : ℝ) / n)| ≤
          (n : ℝ) * ((k : ℝ) ^ 5 /
            (2 * (n : ℝ) ^ 4)) := by gcongr
      _ ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by
        calc
          (n : ℝ) * ((k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 4)) =
              (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 3) := by
            field_simp [hnR.ne']
          _ ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by
            have hnonneg : 0 ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by positivity
            calc
              (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 3) =
                  (1 / 2 : ℝ) *
                    ((k : ℝ) ^ 5 / (n : ℝ) ^ 3) := by ring
              _ ≤ 1 * ((k : ℝ) ^ 5 / (n : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnonneg
              _ = (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := one_mul _
  have hrbound : ∀ r ∈ Finset.range (k * n),
      |logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)| ≤
        (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by
    intro r hr
    have hrleNat : r ≤ k * n := (Finset.mem_range.mp hr).le
    have hrle : (r : ℝ) / (n : ℝ) ^ 2 ≤ (k : ℝ) / n := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).2
      have hrleR : (r : ℝ) ≤ (k : ℝ) * n := by exact_mod_cast hrleNat
      calc
        (r : ℝ) ≤ (k : ℝ) * n := hrleR
        _ = ((k : ℝ) / n) * (n : ℝ) ^ 2 := by
          field_simp [hnR.ne']
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) ^ 2 := by positivity
    have hrem := abs_logCubicRemainder_le_half_pow hr0
      (hrle.trans hkhalf)
    calc
      |logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)| ≤
          ((r : ℝ) / (n : ℝ) ^ 2) ^ 4 / 2 := hrem
      _ ≤ ((k : ℝ) / n) ^ 4 / 2 := by gcongr
      _ = (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by ring
  have hB : |B| ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by
    dsimp only [B]
    calc
      |∑ r ∈ Finset.range (k * n),
          logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)| ≤
          ∑ r ∈ Finset.range (k * n),
            |logCubicRemainder ((r : ℝ) / (n : ℝ) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k * n),
          (k : ℝ) ^ 4 / (2 * (n : ℝ) ^ 4) := by
        exact Finset.sum_le_sum fun r hr ↦ hrbound r hr
      _ = (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 3) := by
        simp [Nat.cast_mul]
        field_simp [hnR.ne']
      _ ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by
        have hnonneg : 0 ≤ (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := by positivity
        calc
          (k : ℝ) ^ 5 / (2 * (n : ℝ) ^ 3) =
              (1 / 2 : ℝ) * ((k : ℝ) ^ 5 / (n : ℝ) ^ 3) := by ring
          _ ≤ 1 * ((k : ℝ) ^ 5 / (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnonneg
          _ = (k : ℝ) ^ 5 / (n : ℝ) ^ 3 := one_mul _
  have hinvbound : ∀ j ∈ Finset.range k,
      |inverseQuadraticRemainder ((j : ℝ) / n)| ≤
        2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
    intro j hj
    have hjk : j ≤ k := (Finset.mem_range.mp hj).le
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have hjle : (j : ℝ) / n ≤ (k : ℝ) / n := by gcongr
    have hrem := abs_inverseQuadraticRemainder_le_two_mul_cube hj0
      (hjle.trans hkhalf)
    calc
      |inverseQuadraticRemainder ((j : ℝ) / n)| ≤
          2 * ((j : ℝ) / n) ^ 3 := hrem
      _ ≤ 2 * ((k : ℝ) / n) ^ 3 := by gcongr
      _ = 2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by ring
  have hC : |C| ≤ (k : ℝ) ^ 4 / (n : ℝ) ^ 3 := by
    dsimp only [C]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) *
          |∑ j ∈ Finset.range k,
            inverseQuadraticRemainder ((j : ℝ) / n)| ≤
          (1 / 2 : ℝ) *
            ∑ j ∈ Finset.range k,
              |inverseQuadraticRemainder ((j : ℝ) / n)| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2 : ℝ) *
          ∑ _j ∈ Finset.range k,
            (2 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj ↦ hinvbound j hj) (by norm_num)
      _ = (k : ℝ) ^ 4 / (n : ℝ) ^ 3 := by
        simp
        ring
  have hT : |T| ≤ ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 + (k : ℝ)) /
      (n : ℝ) ^ 3 := by
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlast : (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4) ≤
        (k : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 12 * (n : ℝ) ^ 4)
        (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)).2
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg (k : ℝ))
      have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        exact pow_le_pow_right₀ hnOne (by norm_num)
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity]
    dsimp only [T]
    calc
      |(k : ℝ) / (12 * (n : ℝ) ^ 3) -
          (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) +
          (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4)| ≤
          |(k : ℝ) / (12 * (n : ℝ) ^ 3) -
            (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3)| +
          |(k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4)| := abs_add_le _ _
      _ ≤ (|(k : ℝ) / (12 * (n : ℝ) ^ 3)| +
            |(k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3)|) +
          |(k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4)| := by
        gcongr
        exact abs_sub _ _
      _ =
          (k : ℝ) / (12 * (n : ℝ) ^ 3) +
            (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) +
            (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
      _ ≤ ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 + (k : ℝ)) /
          (n : ℝ) ^ 3 := by
        have hfirst : (k : ℝ) / (12 * (n : ℝ) ^ 3) ≤
            (k : ℝ) / (n : ℝ) ^ 3 := by
          apply (div_le_div_iff₀
            (by positivity : (0 : ℝ) < 12 * (n : ℝ) ^ 3)
            (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)).2
          nlinarith [mul_nonneg hk0
            (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)]
        have hmiddle : (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) ≤
            (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
          apply (div_le_div_iff₀
            (by positivity : (0 : ℝ) < 6 * (n : ℝ) ^ 3)
            (by positivity : (0 : ℝ) < (n : ℝ) ^ 3)).2
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 3 by positivity,
            show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
        calc
          (k : ℝ) / (12 * (n : ℝ) ^ 3) +
              (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 3) +
              (k : ℝ) ^ 2 / (12 * (n : ℝ) ^ 4) ≤
            (k : ℝ) / (n : ℝ) ^ 3 +
              (k : ℝ) ^ 3 / (n : ℝ) ^ 3 +
              (k : ℝ) ^ 2 / (n : ℝ) ^ 3 := by linarith
          _ = _ := by ring
  rw [log_wormaldLLW_div_refined_asymptotic_remainder_identity hkn]
  change |A - B - C + T| ≤ _
  have hAB : |A - B| ≤ |A| + |B| := abs_sub A B
  have hABC : |A - B - C| ≤ |A - B| + |C| := abs_sub (A - B) C
  have hsum : |A - B - C + T| ≤ |A - B - C| + |T| := abs_add_le _ _
  calc
    |A - B - C + T| ≤ |A - B - C| + |T| := hsum
    _ ≤ (|A - B| + |C|) + |T| := by gcongr
    _ ≤ ((|A| + |B|) + |C|) + |T| := by gcongr
    _ ≤ (((k : ℝ) ^ 5 / (n : ℝ) ^ 3 +
          (k : ℝ) ^ 5 / (n : ℝ) ^ 3) +
          (k : ℝ) ^ 4 / (n : ℝ) ^ 3) +
          ((k : ℝ) ^ 3 + (k : ℝ) ^ 2 + (k : ℝ)) /
            (n : ℝ) ^ 3 := by gcongr
    _ = (2 * (k : ℝ) ^ 5 + (k : ℝ) ^ 4 + (k : ℝ) ^ 3 +
          (k : ℝ) ^ 2 + (k : ℝ)) / (n : ℝ) ^ 3 := by ring

end LatinRectangles
