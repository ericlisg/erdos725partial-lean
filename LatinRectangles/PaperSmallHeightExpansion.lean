import LatinRectangles.SmallHeightChecks
import LatinRectangles.Enumeration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The literal height-two expansion

This file turns the exact derangement formula for `L_{2,n}` into the
coefficient expansion displayed in the paper.  A quantitative remainder
bound is proved first; the final theorem packages it as `O(n⁻⁵)`.
-/

open Filter
open scoped Topology

namespace LatinRectangles

/-- The three displayed terms in the paper's height-two check. -/
noncomputable def heightTwoPaperMainTerm (n : ℕ) : ℝ :=
  -(1 / (6 * (n : ℝ) ^ 2)) - 1 / (4 * (n : ℝ) ^ 3) -
    3 / (10 * (n : ℝ) ^ 4)

/-- The fifth-order logarithmic remainder in the convenient sign
convention `log(1-q) + sum_{j=1}^5 q^j/j`. -/
noncomputable def heightTwoLogRemainder (q : ℝ) : ℝ :=
  Real.log (1 - q) + q + q ^ 2 / 2 + q ^ 3 / 3 + q ^ 4 / 4 + q ^ 5 / 5

/-- The remainder after expanding `q/(2(1-q))` through degree four. -/
noncomputable def heightTwoInverseRemainder (q : ℝ) : ℝ :=
  q / (2 * (1 - q)) - (q / 2 + q ^ 2 / 2 + q ^ 3 / 2 + q ^ 4 / 2)

theorem heightTwoInverseRemainder_eq {q : ℝ} (hq : q ≠ 1) :
    heightTwoInverseRemainder q = q ^ 5 / (2 * (1 - q)) := by
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  unfold heightTwoInverseRemainder
  field_simp [hden]
  ring

/-- A simple polynomial lower bound on `(n+1)!`, sufficient to absorb the
derangement error into the fifth-order remainder. -/
theorem one_div_factorial_succ_le_thirty_two_div_pow_five
    {n : ℕ} (hn : 6 ≤ n) :
    1 / (((n + 1).factorial : ℕ) : ℝ) ≤ 32 / (n : ℝ) ^ 5 := by
  have hfac := @Nat.factorial_mul_pow_le_factorial (n - 4) 5
  have hsubOne : n - 4 + 1 = n - 3 := by omega
  have hsubFive : n - 4 + 5 = n + 1 := by omega
  rw [hsubOne, hsubFive] at hfac
  have hfactOne : 1 ≤ (n - 4).factorial :=
    Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbase : (n - 3) ^ 5 ≤ (n + 1).factorial := by
    calc
      (n - 3) ^ 5 = 1 * (n - 3) ^ 5 := by simp
      _ ≤ (n - 4).factorial * (n - 3) ^ 5 :=
        Nat.mul_le_mul_right _ hfactOne
      _ ≤ (n + 1).factorial := hfac
  have hnbase : n ≤ 2 * (n - 3) := by omega
  have hpow : n ^ 5 ≤ (2 * (n - 3)) ^ 5 :=
    Nat.pow_le_pow_left hnbase 5
  have hnat : n ^ 5 ≤ 32 * (n + 1).factorial := by
    calc
      n ^ 5 ≤ (2 * (n - 3)) ^ 5 := hpow
      _ = 32 * (n - 3) ^ 5 := by ring
      _ ≤ 32 * (n + 1).factorial := Nat.mul_le_mul_left 32 hbase
  have hreal : (n : ℝ) ^ 5 ≤
      32 * (((n + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  apply (div_le_div_iff₀
    (by positivity : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ))
    (by positivity : (0 : ℝ) < (n : ℝ) ^ 5)).2
  simpa using hreal

theorem abs_heightTwoLogRemainder_le {q : ℝ}
    (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    |heightTwoLogRemainder q| ≤ q ^ 6 / (1 - q) := by
  have hqabs : |q| < 1 := by
    rw [abs_of_nonneg hq0]
    exact hqhalf.trans_lt (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le hqabs 5
  convert h using 1
  · unfold heightTwoLogRemainder
    norm_num [Finset.sum_range_succ]
    ring_nf
  · rw [abs_of_nonneg hq0]

/-- Fully explicit fifth-order error estimate.  The round constant `200`
simultaneously covers the logarithmic Taylor tail, the geometric tail in
`1/(n-1)`, and the exponentially smaller derangement error. -/
theorem abs_log_rectangleCount_two_div_refined_sub_main_le
    {n : ℕ} (hn : 6 ≤ n) :
    |Real.log ((rectangleCount 2 n : ℝ) / refinedNormalization 2 n) -
        heightTwoPaperMainTerm n| ≤ 200 / (n : ℝ) ^ 5 := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnR6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hfacne : (((n.factorial : ℕ) : ℝ)) ≠ 0 := by positivity
  let q : ℝ := 1 / (n : ℝ)
  let d : ℝ := (numDerangements n : ℝ) / (n.factorial : ℝ)
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hqhalf : q ≤ 1 / 2 := by
    dsimp only [q]
    apply (div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)).2
    nlinarith
  have hqone : q < 1 := hqhalf.trans_lt (by norm_num)
  have honeq : 0 < 1 - q := sub_pos.mpr hqone
  have hinvfac := one_div_factorial_succ_le_thirty_two_div_pow_five hn
  obtain ⟨eps, hderangement, heps⟩ :=
    numDerangements_eq_factorial_mul_exp_neg_one_one_add_error n
  have hexpThree : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hepsPow : |eps| ≤ 96 / (n : ℝ) ^ 5 := by
    calc
      |eps| ≤ Real.exp 1 / (((n + 1).factorial : ℕ) : ℝ) := heps
      _ = Real.exp 1 *
          (1 / (((n + 1).factorial : ℕ) : ℝ)) := by ring
      _ ≤ 3 * (32 / (n : ℝ) ^ 5) := by
        exact mul_le_mul hexpThree hinvfac (by positivity) (by norm_num)
      _ = 96 / (n : ℝ) ^ 5 := by ring
  have hepsHalf : |eps| ≤ 1 / 2 := by
    apply hepsPow.trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 5)).2
    have hp : (6 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := by gcongr
    nlinarith
  have honeps : 0 < 1 + eps := by
    have := (abs_le.mp hepsHalf).1
    linarith
  have hd : d = Real.exp (-1) * (1 + eps) := by
    dsimp only [d]
    rw [hderangement]
    field_simp [hfacne]
  have hdpos : 0 < d := by rw [hd]; positivity
  have hlogd : Real.log d + 1 = Real.log (1 + eps) := by
    rw [hd, Real.log_mul (Real.exp_ne_zero _) honeps.ne', Real.log_exp]
    ring
  have hlogDerangement : |Real.log d + 1| ≤
      192 / (n : ℝ) ^ 5 := by
    rw [hlogd]
    have hlocal := abs_log_le_two_abs_sub_one honeps (by simpa using hepsHalf)
    calc
      |Real.log (1 + eps)| ≤ 2 * |(1 + eps) - 1| := hlocal
      _ = 2 * |eps| := by ring_nf
      _ ≤ 2 * (96 / (n : ℝ) ^ 5) := by gcongr
      _ = 192 / (n : ℝ) ^ 5 := by ring
  have hlogRemBase := abs_heightTwoLogRemainder_le hq0 hqhalf
  have hlogRem : |(n : ℝ) * heightTwoLogRemainder q| ≤
      2 / (n : ℝ) ^ 5 := by
    rw [abs_mul, abs_of_pos hnR]
    calc
      (n : ℝ) * |heightTwoLogRemainder q| ≤
          (n : ℝ) * (q ^ 6 / (1 - q)) := by gcongr
      _ ≤ (n : ℝ) * (q ^ 6 / (1 / 2 : ℝ)) := by
        gcongr
        linarith
      _ = 2 / (n : ℝ) ^ 5 := by
        dsimp only [q]
        field_simp [hnR.ne']
  have hinvRemEq := heightTwoInverseRemainder_eq (q := q) hqone.ne
  have hinvRem : |heightTwoInverseRemainder q| ≤
      1 / (n : ℝ) ^ 5 := by
    rw [hinvRemEq, abs_of_nonneg (div_nonneg (pow_nonneg hq0 _)
      (mul_nonneg (by norm_num) honeq.le))]
    calc
      q ^ 5 / (2 * (1 - q)) ≤ q ^ 5 / 1 := by
        gcongr
        linarith
      _ = 1 / (n : ℝ) ^ 5 := by
        dsimp only [q]
        field_simp [hnR.ne']
  have hratio :
      (rectangleCount 2 n : ℝ) / refinedNormalization 2 n =
        d / ((1 - q) ^ n * Real.exp (1 / (2 * (n - 1 : ℕ)))) := by
    rw [rectangleCount_two_div_refinedNormalization (by omega : 2 < n)]
    dsimp only [d, q]
    field_simp [hfacne]
  have hdenpos : 0 <
      (1 - q) ^ n * Real.exp (1 / (2 * (n - 1 : ℕ))) := by positivity
  have hlogratio :
      Real.log ((rectangleCount 2 n : ℝ) / refinedNormalization 2 n) =
        Real.log d - (n : ℝ) * Real.log (1 - q) -
          1 / (2 * (n - 1 : ℕ)) := by
    rw [hratio, Real.log_div hdpos.ne' hdenpos.ne',
      Real.log_mul (pow_ne_zero _ honeq.ne') (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  have hinvRewrite :
      1 / (2 * (n - 1 : ℕ) : ℝ) = q / (2 * (1 - q)) := by
    dsimp only [q]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp [hnR.ne']
    ring
  have hidentity :
      Real.log ((rectangleCount 2 n : ℝ) / refinedNormalization 2 n) -
          heightTwoPaperMainTerm n =
        (Real.log d + 1) - (n : ℝ) * heightTwoLogRemainder q -
          heightTwoInverseRemainder q := by
    rw [hlogratio, hinvRewrite]
    unfold heightTwoPaperMainTerm heightTwoLogRemainder
    unfold heightTwoInverseRemainder
    dsimp only [q]
    field_simp [hnR.ne']
    ring
  rw [hidentity]
  calc
    |(Real.log d + 1) - (n : ℝ) * heightTwoLogRemainder q -
        heightTwoInverseRemainder q| ≤
        |Real.log d + 1| + |(n : ℝ) * heightTwoLogRemainder q| +
        |heightTwoInverseRemainder q| := by
      calc
        |(Real.log d + 1) - (n : ℝ) * heightTwoLogRemainder q -
            heightTwoInverseRemainder q| ≤
            |(Real.log d + 1) - (n : ℝ) * heightTwoLogRemainder q| +
              |heightTwoInverseRemainder q| := abs_sub _ _
        _ ≤ (|Real.log d + 1| +
              |(n : ℝ) * heightTwoLogRemainder q|) +
            |heightTwoInverseRemainder q| := by
          have hab := abs_sub (Real.log d + 1)
            ((n : ℝ) * heightTwoLogRemainder q)
          linarith
    _ ≤ 192 / (n : ℝ) ^ 5 + 2 / (n : ℝ) ^ 5 +
        1 / (n : ℝ) ^ 5 := by gcongr
    _ ≤ 200 / (n : ℝ) ^ 5 := by
      have hpowpos : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
      field_simp [hpowpos.ne']
      norm_num

/-- Literal formal version of

`log(L_{2,n}/refinedNormalization(2,n))
   = -1/(6n²) - 1/(4n³) - 3/(10n⁴) + O(n⁻⁵)`.
-/
theorem log_rectangleCount_two_div_refined_eq_paper_expansion :
    (fun n : ℕ ↦
      Real.log ((rectangleCount 2 n : ℝ) / refinedNormalization 2 n) -
        heightTwoPaperMainTerm n) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨200, ?_⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h := abs_log_rectangleCount_two_div_refined_sub_main_le hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hinvpos : (0 : ℝ) < ((n : ℝ) ^ 5)⁻¹ := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 5), div_eq_mul_inv, inv_pow,
      abs_of_pos hinvpos] using h

end LatinRectangles
