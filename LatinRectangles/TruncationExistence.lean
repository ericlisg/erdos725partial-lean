import LatinRectangles.TruncationParameters
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Eventual existence of admissible truncation orders

We use a fixed binary-logarithmic order.  This is equivalent in strength to
the paper's adaptive logarithmic cutoff and is slightly simpler to package
for a prescribed sublinear sequence.
-/

open Filter Asymptotics
open scoped Topology

namespace LatinRectangles

def standardTruncationOrder (n : ℕ) : ℕ :=
  max 3 (Nat.log 2 n + 1)

theorem standardTruncationOrder_ge_three (n : ℕ) :
    3 ≤ standardTruncationOrder n := by
  exact le_max_left _ _

theorem standardTruncationOrder_le_log_add_four (n : ℕ) :
    standardTruncationOrder n ≤ Nat.log 2 n + 4 := by
  unfold standardTruncationOrder
  apply max_le <;> omega

theorem standardTruncationOrder_tendsto_atTop :
    Tendsto standardTruncationOrder atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
  have hlog : M ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) hn
  unfold standardTruncationOrder
  omega

/-- A binary logarithm raised to any fixed power is eventually smaller than
the ambient dimension; the ninth power is the one needed by our deliberately
coarse partition-weight bound. -/
theorem eventually_standardTruncationOrder_pow_nine_le :
    ∀ᶠ n : ℕ in atTop, standardTruncationOrder n ^ 9 ≤ n := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlo : (fun n : ℕ ↦ Real.logb 2 (n : ℝ) ^ 9) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_pow_logb_id_atTop.comp_tendsto hnat
  have hbound := (isLittleO_iff.1 hlo)
    (show (0 : ℝ) < 1 / 512 by norm_num)
  have hlogtop : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp hnat
  filter_upwards [hbound, hlogtop.eventually_ge_atTop 4] with n hn hlog
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.natLog_le_logb n 2
  have hR : (standardTruncationOrder n : ℝ) ≤
      2 * Real.logb 2 (n : ℝ) := by
    have hRnat : standardTruncationOrder n ≤ Nat.log 2 n + 4 := by
      unfold standardTruncationOrder
      apply max_le
      · omega
      · omega
    have hRcast : (standardTruncationOrder n : ℝ) ≤
        (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hRnat
    linarith
  have hpow : (standardTruncationOrder n : ℝ) ^ 9 ≤
      (2 * Real.logb 2 (n : ℝ)) ^ 9 :=
    pow_le_pow_left₀ (by positivity) hR 9
  have hn' : Real.logb 2 (n : ℝ) ^ 9 ≤ (1 / 512 : ℝ) * n := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg hlog0,
      abs_of_nonneg hn0] using hn
  have hreal : (standardTruncationOrder n : ℝ) ^ 9 ≤ (n : ℝ) := by
    calc
      (standardTruncationOrder n : ℝ) ^ 9 ≤
          (2 * Real.logb 2 (n : ℝ)) ^ 9 := hpow
      _ = 512 * Real.logb 2 (n : ℝ) ^ 9 := by ring
      _ ≤ (n : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- Any fixed multiple of the cutoff cube is eventually below `n`; this is
the finite threshold used to sum the higher-excess geometric series. -/
theorem eventually_const_mul_standardTruncationOrder_cube_le
    (A : ℝ) (_hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      A * (standardTruncationOrder n : ℝ) ^ 3 ≤ (n : ℝ) := by
  obtain ⟨M : ℕ, hM⟩ := exists_nat_ge A
  filter_upwards [eventually_standardTruncationOrder_pow_nine_le,
    standardTruncationOrder_tendsto_atTop.eventually_ge_atTop (max 1 M)]
      with n hRnine hRlarge
  have hMR : M ≤ standardTruncationOrder n := le_trans (le_max_right 1 M) hRlarge
  have hRone : 1 ≤ standardTruncationOrder n :=
    le_trans (le_max_left 1 M) hRlarge
  have hRleSix : standardTruncationOrder n ≤ standardTruncationOrder n ^ 6 := by
    calc
      standardTruncationOrder n = standardTruncationOrder n ^ 1 := by simp
      _ ≤ standardTruncationOrder n ^ 6 :=
        pow_le_pow_right' hRone (by omega)
  have hAtoSix : A ≤ (standardTruncationOrder n : ℝ) ^ 6 := by
    have hMreal : A ≤ (M : ℝ) := hM
    have hMRsix : M ≤ standardTruncationOrder n ^ 6 :=
      hMR.trans hRleSix
    exact hMreal.trans (by exact_mod_cast hMRsix)
  calc
    A * (standardTruncationOrder n : ℝ) ^ 3 ≤
        (standardTruncationOrder n : ℝ) ^ 6 *
          (standardTruncationOrder n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hAtoSix (by positivity)
    _ = (standardTruncationOrder n : ℝ) ^ 9 := by ring
    _ ≤ (n : ℝ) := by exact_mod_cast hRnine

/-- The harmless mismatch between the constants `6` and `4e` in the two
cluster majorants grows by at most a linear factor in `n` at our cutoff. -/
theorem three_div_exp_pow_standardTruncationOrder_le {n : ℕ} (hn : 0 < n) :
    (3 / Real.exp 1 : ℝ) ^ standardTruncationOrder n ≤ 16 * (n : ℝ) := by
  have hbase0 : 0 ≤ (3 / Real.exp 1 : ℝ) := by positivity
  have hbase2 : (3 / Real.exp 1 : ℝ) ≤ 2 := by
    have he := Real.exp_one_gt_two
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    nlinarith
  have hpowbase : (3 / Real.exp 1 : ℝ) ^ standardTruncationOrder n ≤
      (2 : ℝ) ^ standardTruncationOrder n :=
    pow_le_pow_left₀ hbase0 hbase2 _
  have htwoNat : 2 ^ standardTruncationOrder n ≤ 16 * n := by
    calc
      2 ^ standardTruncationOrder n ≤ 2 ^ (Nat.log 2 n + 4) :=
        Nat.pow_le_pow_right (by omega)
          (standardTruncationOrder_le_log_add_four n)
      _ = 16 * 2 ^ Nat.log 2 n := by
        rw [pow_add]
        norm_num
        ring
      _ ≤ 16 * n := Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 hn.ne')
  exact hpowbase.trans (by exact_mod_cast htwoNat)

/-- Once the dimensionless ratio is at most `1/16`, the binary-logarithmic
cutoff forces its tail below `n⁻⁴`. -/
theorem pow_standardTruncationOrder_le_inv_four {n : ℕ} {q : ℝ}
    (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 16) :
    q ^ standardTruncationOrder n ≤ ((n : ℝ)⁻¹) ^ 4 := by
  let L : ℕ := Nat.log 2 n + 1
  have hLR : L ≤ standardTruncationOrder n := by
    unfold L standardTruncationOrder
    exact le_max_right _ _
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  have hdrop : q ^ standardTruncationOrder n ≤ q ^ L :=
    pow_le_pow_of_le_one hq0 hq1 hLR
  have hbase : q ^ L ≤ (1 / 16 : ℝ) ^ L :=
    pow_le_pow_left₀ hq0 hq L
  have hpowNat : n < 2 ^ L := by
    dsimp [L]
    exact Nat.lt_pow_succ_log_self (by omega) n
  have hpowNatFour : n ^ 4 < 16 ^ L := by
    calc
      n ^ 4 < (2 ^ L) ^ 4 := Nat.pow_lt_pow_left hpowNat (by omega)
      _ = 16 ^ L := by
        rw [← pow_mul, Nat.mul_comm L 4, pow_mul]
        norm_num
  have hpowReal : (n : ℝ) ^ 4 < (16 : ℝ) ^ L := by
    exact_mod_cast hpowNatFour
  have hinv : 1 / ((16 : ℝ) ^ L) < 1 / (n : ℝ) ^ 4 :=
    one_div_lt_one_div_of_lt (by positivity) hpowReal
  calc
    q ^ standardTruncationOrder n ≤ q ^ L := hdrop
    _ ≤ (1 / 16 : ℝ) ^ L := hbase
    _ = 1 / (16 : ℝ) ^ L := by rw [one_div_pow]
    _ ≤ 1 / (n : ℝ) ^ 4 := hinv.le
    _ = ((n : ℝ)⁻¹) ^ 4 := by simp [one_div, inv_pow]

/-- Every prescribed sublinear nonnegative line-norm sequence eventually
admits the standard logarithmic truncation order. -/
theorem eventually_valid_standardTruncationParameters
    (s : ℕ → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hsublinear : Tendsto (fun n : ℕ ↦ s n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      ValidTruncationParameters n (s n) (standardTruncationOrder n) := by
  have hratio : Tendsto (fun n : ℕ ↦ truncationRatio n (s n))
      atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun n : ℕ ↦ (4 * Real.exp 1) * (s n / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds (x := (4 * Real.exp 1 : ℝ))).mul hsublinear)
    convert hmul using 1
    ext n
    unfold truncationRatio
    ring
  have hratioSmall : ∀ᶠ n : ℕ in atTop,
      truncationRatio n (s n) < (1 / 16 : ℝ) :=
    (tendsto_order.1 hratio).2 (1 / 16) (by norm_num)
  filter_upwards [hs, hratioSmall,
    eventually_standardTruncationOrder_pow_nine_le,
    eventually_ge_atTop 2] with n hsn hqsmall hRpow hn
  have hnpos : 0 < n := by omega
  have hq0 : 0 ≤ truncationRatio n (s n) := by
    unfold truncationRatio
    positivity
  refine
    { n_ge_two := hn
      s_nonneg := hsn
      R_ge_three := standardTruncationOrder_ge_three n
      ratio_le_quarter := hqsmall.le.trans (by norm_num)
      ratio_pow_le := pow_standardTruncationOrder_le_inv_four
        hnpos hq0 hqsmall.le
      R_pow_nine_le := hRpow }

/-- At the standard cutoff, the analytic matching-cluster tail is already
of order `s/n²`; no residual exponential factor remains. -/
theorem matchingClusterSeries_tail_le_standard {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s (standardTruncationOrder n))
    (hE : SmallLineNormConditions E s C₀)
    (ht : (n : ℝ) / 2 ≤ t) :
    |∑' k : ℕ,
        t⁻¹ ^ (standardTruncationOrder n + k + 1) *
          matchingClusterCoefficient E (standardTruncationOrder n + k + 1)| ≤
      96 * s / (n : ℝ) ^ 2 := by
  have htail := hp.matchingClusterSeries_tail_le_ratio_pow hE ht
  have hfactor := three_div_exp_pow_standardTruncationOrder_le hp.n_pos
  have hn0 := hp.n_real_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.n_ge_two
  calc
    |∑' k : ℕ,
        t⁻¹ ^ (standardTruncationOrder n + k + 1) *
          matchingClusterCoefficient E (standardTruncationOrder n + k + 1)| ≤
      12 * s * (3 / Real.exp 1) ^ standardTruncationOrder n *
        ((n : ℝ)⁻¹) ^ 4 := htail
    _ ≤ 12 * s * (16 * (n : ℝ)) * ((n : ℝ)⁻¹) ^ 4 := by
      gcongr
      exact mul_nonneg (by norm_num) hp.s_nonneg
    _ ≤ 96 * s / (n : ℝ) ^ 2 := by
      have hs : 0 ≤ s * ((n : ℝ) - 2) :=
        mul_nonneg hp.s_nonneg (sub_nonneg.mpr hn2)
      field_simp [hn0.ne']
      nlinarith [hs]

end LatinRectangles
