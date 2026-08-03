import LatinRectangles.Enumeration
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order.OrderClosed

/-! # Uniform sublinear consequences of the finite enumeration theorem -/

open scoped BigOperators Topology
open Filter

namespace LatinRectangles

theorem eventually_lt_self_of_sublinear (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, K n < n := by
  have hratio : ∀ᶠ n : ℕ in atTop, (K n : ℝ) / (n : ℝ) < 1 :=
    (tendsto_order.1 hK).2 1 zero_lt_one
  filter_upwards [hratio, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hpos
  have hcast : (K n : ℝ) < n := by
    exact (div_lt_one hnpos).mp hn
  exact_mod_cast hcast

theorem eventually_sublinear_smallness (K : ℕ → ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, C * (K n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := by
  have hscaled : Tendsto
      (fun n : ℕ ↦ C * ((K n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hK)
  have hhalf : ∀ᶠ n : ℕ in atTop,
      C * ((K n : ℝ) / (n : ℝ)) < 1 / 2 :=
    (tendsto_order.1 hscaled).2 (1 / 2) (by norm_num)
  filter_upwards [hhalf, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hnreal
  have hnonneg : 0 ≤ C * ((K n : ℝ) / (n : ℝ)) := by positivity
  calc
    C * (K n : ℝ) / (n : ℝ) ^ 2 =
        (C * ((K n : ℝ) / (n : ℝ))) / (n : ℝ) := by
          field_simp [hnpos.ne']
    _ ≤ C * ((K n : ℝ) / (n : ℝ)) :=
      (div_le_self hnonneg hnreal)
    _ ≤ 1 / 2 := hn.le

/-- An eventual one-step estimate through height `K n` gives, uniformly for
every `k ≤ K n`, the finite logarithmic bound from `Enumeration`. -/
theorem eventually_uniform_log_bound_of_one_step
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
        C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  filter_upwards [eventually_lt_self_of_sublinear K hsublinear,
    eventually_sublinear_smallness K hC hsublinear,
    hstep] with n hn hsn hstepn
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  apply quantitative_enumeration_of_one_step hkn hC
  · calc
      C * (k : ℝ) / (n : ℝ) ^ 2 ≤
          C * (K n : ℝ) / (n : ℝ) ^ 2 := by
            gcongr
      _ ≤ 1 / 2 := hsn
  · intro m hm
    exact hstepn m (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hm) hk))

/-- The correction between the refined and headline normalizations vanishes
uniformly on every sublinear height range. -/
theorem tendsto_sublinear_coarse_correction (K : ℕ → ℕ)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (K n : ℝ) / (2 * (n - K n : ℕ))) atTop (𝓝 0) := by
  have hden : Tendsto
      (fun n : ℕ ↦ (2 : ℝ) * (1 - (K n : ℝ) / (n : ℝ)))
      atTop (𝓝 ((2 : ℝ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hsublinear)
  have hquot : Tendsto
      (fun n : ℕ ↦ ((K n : ℝ) / (n : ℝ)) /
        ((2 : ℝ) * (1 - (K n : ℝ) / (n : ℝ))))
      atTop (𝓝 0) := by
    simpa using hsublinear.div hden
      (by norm_num : (2 : ℝ) * (1 - 0) ≠ 0)
  apply hquot.congr'
  filter_upwards [eventually_lt_self_of_sublinear K hsublinear,
    eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdiffNat : 0 < n - K n := Nat.sub_pos_of_lt hn
  have hdiff : (0 : ℝ) < (n - K n : ℕ) := by exact_mod_cast hdiffNat
  rw [Nat.cast_sub hn.le]
  field_simp [hnreal.ne', hdiff.ne']

/-- Uniform logarithmic form of the original Godsil--McKay normalization. -/
theorem eventually_uniform_coarse_log_bound_of_one_step
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
        C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
          (k : ℝ) / (2 * (n - k : ℕ)) := by
  filter_upwards [eventually_lt_self_of_sublinear K hsublinear,
    eventually_sublinear_smallness K hC hsublinear,
    hstep] with n hn hsn hstepn
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  apply quantitative_enumeration_coarse_of_one_step hkn hC
  · calc
      C * (k : ℝ) / (n : ℝ) ^ 2 ≤
          C * (K n : ℝ) / (n : ℝ) ^ 2 := by
            gcongr
      _ ≤ 1 / 2 := hsn
  · intro m hm
    exact hstepn m (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hm) hk))

theorem eventually_uniform_relative_convergence
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / refinedNormalization k n - 1| < ε := by
  intro ε hε
  have hscale : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hsublinear.pow 2))
  have hsmall : ∀ᶠ n : ℕ in atTop,
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) < min 1 (ε / 2) :=
    (tendsto_order.1 hscale).2 _ (lt_min (by norm_num) (half_pos hε))
  filter_upwards [eventually_uniform_log_bound_of_one_step K hC hsublinear hstep,
    eventually_lt_self_of_sublinear K hsublinear, hsmall,
    eventually_gt_atTop (0 : ℕ)] with n hlog hn hsn hnpos
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  have hratio : 0 < (rectangleCount k n : ℝ) / refinedNormalization k n :=
    div_pos (by exact_mod_cast rectangleCount_pos_of_le hkn.le)
      (refinedNormalization_pos hkn)
  have hcast : (k : ℝ) ≤ K n := by exact_mod_cast hk
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlog' := hlog k hk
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
    hlog'.trans (hbound.trans (hsn.le.trans (min_le_left _ _)))
  rw [← Real.exp_log hratio]
  exact (Real.abs_exp_sub_one_le habslog).trans_lt
    (by
      calc
        2 * |Real.log ((rectangleCount k n : ℝ) /
            refinedNormalization k n)| ≤
            2 * (C * (((K n : ℝ) / (n : ℝ)) ^ 2)) := by
          gcongr
          exact hlog'.trans hbound
        _ < 2 * (ε / 2) := by
          gcongr
          exact lt_of_lt_of_le hsn (min_le_right _ _)
        _ = ε := by ring)

/-- Uniform relative convergence for the original, coarser
Godsil--McKay normalization displayed in the paper's abstract. -/
theorem eventually_uniform_coarse_relative_convergence
    (K : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ K n,
      |(rectangleCount k n : ℝ) / coarseNormalization k n - 1| < ε := by
  intro ε hε
  have hrefined : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hsublinear.pow 2))
  have htotal : Tendsto
      (fun n : ℕ ↦ C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
        (K n : ℝ) / (2 * (n - K n : ℕ))) atTop (𝓝 0) := by
    simpa using hrefined.add (tendsto_sublinear_coarse_correction K hsublinear)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
          (K n : ℝ) / (2 * (n - K n : ℕ)) < min 1 (ε / 2) :=
    (tendsto_order.1 htotal).2 _ (lt_min (by norm_num) (half_pos hε))
  filter_upwards [eventually_uniform_coarse_log_bound_of_one_step
      K hC hsublinear hstep,
    eventually_lt_self_of_sublinear K hsublinear, hsmall,
    eventually_gt_atTop (0 : ℕ)] with n hlog hn hsn hnpos
  intro k hk
  have hkn : k < n := hk.trans_lt hn
  have hratio : 0 < (rectangleCount k n : ℝ) / coarseNormalization k n :=
    div_pos (by exact_mod_cast rectangleCount_pos_of_le hkn.le)
      (coarseNormalization_pos hkn)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hkreal : (k : ℝ) ≤ K n := by exact_mod_cast hk
  have hKdiffNat : 0 < n - K n := Nat.sub_pos_of_lt hn
  have hkdiffNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hpoly : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by
    calc
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
          C * (K n : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ hC
          nlinarith
        · positivity
      _ = C * (((K n : ℝ) / (n : ℝ)) ^ 2) := by ring
  have hcorrection : (k : ℝ) / (2 * (n - k : ℕ)) ≤
      (K n : ℝ) / (2 * (n - K n : ℕ)) := by
    have hkden : (0 : ℝ) < 2 * (n - k : ℕ) := by positivity
    have hKden : (0 : ℝ) < 2 * (n - K n : ℕ) := by positivity
    rw [div_le_div_iff₀ hkden hKden]
    norm_num only [Nat.cast_sub hkn.le, Nat.cast_sub hn.le]
    nlinarith
  have hbound : C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        (k : ℝ) / (2 * (n - k : ℕ)) ≤
      C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
        (K n : ℝ) / (2 * (n - K n : ℕ)) :=
    add_le_add hpoly hcorrection
  have hlog' := hlog k hk
  have habslog : |Real.log ((rectangleCount k n : ℝ) /
      coarseNormalization k n)| ≤ 1 :=
    hlog'.trans (hbound.trans (hsn.le.trans (min_le_left _ _)))
  rw [← Real.exp_log hratio]
  exact (Real.abs_exp_sub_one_le habslog).trans_lt
    (by
      calc
        2 * |Real.log ((rectangleCount k n : ℝ) /
            coarseNormalization k n)| ≤
            2 * (C * (((K n : ℝ) / (n : ℝ)) ^ 2) +
              (K n : ℝ) / (2 * (n - K n : ℕ))) := by
          gcongr
          exact hlog'.trans hbound
        _ < 2 * (ε / 2) := by
          gcongr
          exact lt_of_lt_of_le hsn (min_le_right _ _)
        _ = ε := by ring)

theorem pointwise_relative_convergence_of_le
    (K k : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ᶠ n in atTop, k n ≤ K n)
    (hsublinear : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hstep : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    Tendsto (fun n ↦ (rectangleCount (k n) n : ℝ) /
      refinedNormalization (k n) n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop,
      k n ≤ K n ∧
      |(rectangleCount (k n) n : ℝ) / refinedNormalization (k n) n - 1| < ε := by
    filter_upwards [hk,
      eventually_uniform_relative_convergence K hC hsublinear hstep ε hε]
      with n hkn hn
    exact ⟨hkn, hn (k n) hkn⟩
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).2⟩

end LatinRectangles
