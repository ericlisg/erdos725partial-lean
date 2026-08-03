import LatinRectangles.SublinearAsymptotic

/-!
# Explicit relative-error rates in the sublinear range

The logarithmic estimates proved in `SublinearAsymptotic` imply the two
uniform big-`O` statements in the paper with absolute, displayed constants.
-/

open Filter
open scoped Topology

namespace LatinRectangles

private theorem eventually_two_mul_le_of_sublinear (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 2 * K n ≤ n := by
  have hscaled : Tendsto
      (fun n : ℕ ↦ (((2 * K n : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n : ℕ ↦ (2 : ℝ) * ((K n : ℝ) / (n : ℝ)))
        atTop (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul hK
    simpa [Nat.cast_mul, mul_div_assoc] using hmul
  filter_upwards [eventually_lt_self_of_sublinear (fun n ↦ 2 * K n) hscaled]
    with n hn
  exact hn.le

private theorem eventually_square_log_smallness (K : ℕ → ℕ) {C : ℝ}
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, C * (((K n : ℝ) / (n : ℝ)) ^ 2) ≤ 1 := by
  have hscale : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hK.pow 2)
  filter_upwards [(tendsto_order.1 hscale).2 1 zero_lt_one] with n hn
  exact hn.le

/-- Explicit uniform version of
`L(k,n) / refinedNormalization(k,n) = 1 + O(k²/n²)`.
The constant is twice the logarithmic one. -/
theorem eventually_uniform_refined_relative_rate_of_one_step
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| ≤
        2 * C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  filter_upwards [eventually_uniform_log_bound_of_one_step K hC hK hstep,
    eventually_lt_self_of_sublinear K hK,
    eventually_square_log_smallness K (C := C) hK,
    eventually_gt_atTop (0 : ℕ)] with n hlog hn hsmall hnpos
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hratio : 0 < (rectangleCount k n : ℝ) / refinedNormalization k n :=
    div_pos (by exact_mod_cast rectangleCount_pos_of_le hkn.le)
      (refinedNormalization_pos hkn)
  have hkreal : (k : ℝ) ≤ K n := by exact_mod_cast hk
  have hbound : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          C * (K n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ hC
          nlinarith
        · positivity
      _ = C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by ring
  have habslog : |Real.log ((rectangleCount k n : ℝ) /
      refinedNormalization k n)| ≤ 1 :=
    (hlog k hk).trans (hbound.trans hsmall)
  rw [← Real.exp_log hratio]
  calc
    |Real.exp (Real.log ((rectangleCount k n : ℝ) /
        refinedNormalization k n)) - 1| ≤
        2 * |Real.log ((rectangleCount k n : ℝ) /
          refinedNormalization k n)| := Real.abs_exp_sub_one_le habslog
    _ ≤ 2 * (C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      gcongr
      exact hlog k hk
    _ = 2 * C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring

/-- The logarithmic estimate for the headline normalization in the paper's
simplified `O(k/n)` form. -/
theorem eventually_uniform_coarse_log_rate_of_one_step
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        (C + 1) * (k : ℝ) / (n : ℝ) := by
  filter_upwards [eventually_uniform_coarse_log_bound_of_one_step K hC hK hstep,
    eventually_lt_self_of_sublinear K hK,
    eventually_two_mul_le_of_sublinear K hK,
    eventually_gt_atTop (0 : ℕ)] with n hlog hn htwo hnpos
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hkhalf : 2 * k ≤ n := (Nat.mul_le_mul_left 2 hk).trans htwo
  have hkreal : (0 : ℝ) ≤ k := by positivity
  have hklen : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
  have hpoly : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      C * (k : ℝ) / (n : ℝ) := by
    have hx : (k : ℝ) / n ≤ 1 := (div_le_one hnreal).2 hklen
    have hx0 : 0 ≤ (k : ℝ) / n := by positivity
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 =
          C * (((k : ℝ) / n) ^ 2) := by ring
      _ ≤ C * ((k : ℝ) / n) := by
        gcongr
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
      _ = C * (k : ℝ) / n := by ring
  have hcorr : (k : ℝ) / (2 * (n - k : ℕ)) ≤ (k : ℝ) / n := by
    have hdiffNat : 0 < n - k := Nat.sub_pos_of_lt hkn
    have hden : (0 : ℝ) < 2 * (n - k : ℕ) := by positivity
    rw [div_le_div_iff₀ hden hnreal]
    rw [Nat.cast_sub hkn.le]
    have hkhalfReal : (2 : ℝ) * k ≤ n := by exact_mod_cast hkhalf
    nlinarith
  calc
    |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) := hlog k hk
    _ ≤ C * (k : ℝ) / n + (k : ℝ) / n := add_le_add hpoly hcorr
    _ = (C + 1) * (k : ℝ) / n := by ring

/-- Explicit uniform version of
`L(k,n) / coarseNormalization(k,n) = 1 + O(k/n)`.
The displayed constant depends only on the absolute one-step constant. -/
theorem eventually_uniform_coarse_relative_rate_of_one_step
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| ≤
        2 * (C + 1) * (k : ℝ) / (n : ℝ) := by
  have hrefined : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hK.pow 2)
  have htotal : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
        (K n : ℝ) / (2 * (n - K n : ℕ))) atTop (𝓝 0) := by
    simpa using hrefined.add (tendsto_sublinear_coarse_correction K hK)
  have hsmall : ∀ᶠ n in atTop,
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
        (K n : ℝ) / (2 * (n - K n : ℕ)) ≤ 1 :=
    by
      filter_upwards [(tendsto_order.1 htotal).2 1 zero_lt_one] with n hn
      exact hn.le
  filter_upwards [eventually_uniform_coarse_log_bound_of_one_step K hC hK hstep,
    eventually_lt_self_of_sublinear K hK,
    eventually_two_mul_le_of_sublinear K hK,
    hsmall, eventually_gt_atTop (0 : ℕ)]
      with n hlog hn htwo hsmalln hnpos
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hkhalf : 2 * k ≤ n := (Nat.mul_le_mul_left 2 hk).trans htwo
  have hratio : 0 < (rectangleCount k n : ℝ) / coarseNormalization k n :=
    div_pos (by exact_mod_cast rectangleCount_pos_of_le hkn.le)
      (coarseNormalization_pos hkn)
  have hkreal : (0 : ℝ) ≤ k := by positivity
  have hklen : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
  have hpoly : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      C * (k : ℝ) / (n : ℝ) := by
    have hx : (k : ℝ) / n ≤ 1 := (div_le_one hnreal).2 hklen
    have hx0 : 0 ≤ (k : ℝ) / n := by positivity
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 =
          C * (((k : ℝ) / n) ^ 2) := by ring
      _ ≤ C * ((k : ℝ) / n) := by
        gcongr
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
      _ = C * (k : ℝ) / n := by ring
  have hdiffNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hcorr : (k : ℝ) / (2 * (n - k : ℕ)) ≤ (k : ℝ) / n := by
    have hden : (0 : ℝ) < 2 * (n - k : ℕ) := by positivity
    rw [div_le_div_iff₀ hden hnreal]
    rw [Nat.cast_sub hkn.le]
    have hkhalfReal : (2 : ℝ) * k ≤ n := by exact_mod_cast hkhalf
    nlinarith
  have hrate : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
      (k : ℝ) / (2 * (n - k : ℕ)) ≤
        (C + 1) * (k : ℝ) / n := by
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) ≤
          C * (k : ℝ) / n + (k : ℝ) / n := add_le_add hpoly hcorr
      _ = (C + 1) * (k : ℝ) / n := by ring
  have hkKreal : (k : ℝ) ≤ K n := by exact_mod_cast hk
  have hKdiff : 0 < n - K n := Nat.sub_pos_of_lt hn
  have hpolyK : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          C * (K n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ hC
          nlinarith
        · positivity
      _ = C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by ring
  have hcorrK : (k : ℝ) / (2 * (n - k : ℕ)) ≤
      (K n : ℝ) / (2 * (n - K n : ℕ)) := by
    have hkden : (0 : ℝ) < 2 * (n - k : ℕ) := by positivity
    have hKden : (0 : ℝ) < 2 * (n - K n : ℕ) := by positivity
    rw [div_le_div_iff₀ hkden hKden]
    norm_num only [Nat.cast_sub hkn.le, Nat.cast_sub hn.le]
    nlinarith
  have habslog : |Real.log ((rectangleCount k n : ℝ) /
      coarseNormalization k n)| ≤ 1 :=
    (hlog k hk).trans ((add_le_add hpolyK hcorrK).trans hsmalln)
  rw [← Real.exp_log hratio]
  calc
    |Real.exp (Real.log ((rectangleCount k n : ℝ) /
        coarseNormalization k n)) - 1| ≤
        2 * |Real.log ((rectangleCount k n : ℝ) /
          coarseNormalization k n)| := Real.abs_exp_sub_one_le habslog
    _ ≤ 2 * (C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        (k : ℝ) / (2 * (n - k : ℕ))) := by
      gcongr
      exact hlog k hk
    _ ≤ 2 * ((C + 1) * (k : ℝ) / n) := by gcongr
    _ = 2 * (C + 1) * (k : ℝ) / n := by ring

end LatinRectangles
