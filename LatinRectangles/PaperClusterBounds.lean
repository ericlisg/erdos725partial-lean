import LatinRectangles.MatchingExponential
import LatinRectangles.TruncationParameters

/-!
# The paper's sharp absolute cluster bound

This module retains the exponential constant `exp 1` in the Stirling
estimate.  Together with the square-root factor in Stirling's lower bound,
the existing root-parent tree code gives the paper's prefactor `2`, hence
the tail constant `4`.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The factorial estimate in exactly the form needed for the paper's
cluster majorant. -/
theorem pow_self_div_factorial_le_two_mul_exp_pow_pred
    (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤
      2 * (Real.exp 1) ^ (r - 1) := by
  let u : ℝ := Real.sqrt (2 * Real.pi * r)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu2 : (2 : ℝ) ≤ u := by
    have hrad : (4 : ℝ) ≤ 2 * Real.pi * r := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    have hu0' : 0 ≤ u := by dsimp only [u]; positivity
    have husq : u ^ 2 = 2 * Real.pi * r := by
      dsimp only [u]
      rw [Real.sq_sqrt (by positivity)]
    nlinarith
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu2
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) hrR
  have hbase0 : 0 < ((r : ℝ) / Real.exp 1) ^ r :=
    pow_pos (div_pos hr0 he0) r
  have hstirling := Stirling.le_factorial_stirling r
  have hlower0 : 0 < u * ((r : ℝ) / Real.exp 1) ^ r :=
    mul_pos hu0 hbase0
  have hratio : Real.exp 1 / u ≤ (2 : ℝ) := by
    apply (div_le_iff₀ hu0).2
    have he3 : Real.exp 1 ≤ (3 : ℝ) := Real.exp_one_lt_three.le
    nlinarith
  have hid :
      (r : ℝ) ^ r /
          (u * ((r : ℝ) / Real.exp 1) ^ r) =
        (Real.exp 1) ^ r / u := by
    rw [div_pow]
    field_simp [hu0.ne', he0.ne']
  calc
    (r : ℝ) ^ r / (r.factorial : ℝ) ≤
        (r : ℝ) ^ r /
          (u * ((r : ℝ) / Real.exp 1) ^ r) := by
      exact div_le_div_of_nonneg_left (by positivity) hlower0 hstirling
    _ = (Real.exp 1) ^ r / u := hid
    _ = (Real.exp 1) ^ (r - 1) * (Real.exp 1 / u) := by
      conv_lhs =>
        rw [show r = (r - 1) + 1 by omega, pow_add, pow_one]
      ring
    _ ≤ (Real.exp 1) ^ (r - 1) * 2 := by
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * (Real.exp 1) ^ (r - 1) := by ring

/-- The termwise generic polymer bound in the exact `e Δ` form used in the
paper. -/
theorem absoluteClusterTerm_le_paper_geometric
    {α : Type*} [Fintype α] {r : ℕ}
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r) :
    absoluteClusterTerm R hR a r ≤
      2 * W * (Real.exp 1 * Δ) ^ (r - 1) := by
  have hW0 : 0 ≤ W :=
    (Finset.sum_nonneg fun x _ ↦ ha x).trans hW
  have hsum := ursellActivitySum_le_pow_unconditional
    R hR a ha hW hΔ hΔ0 hr
  have hfac : 0 < (r.factorial : ℝ) := by positivity
  have hratio := pow_self_div_factorial_le_two_mul_exp_pow_pred r hr
  unfold absoluteClusterTerm
  calc
    (1 / (r.factorial : ℝ)) *
        (∑ x : Fin r → α,
          |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
            ∏ i, a (x i)) ≤
      (1 / (r.factorial : ℝ)) *
        ((r : ℝ) ^ r * (W * Δ ^ (r - 1))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) *
        (W * Δ ^ (r - 1)) := by ring
    _ ≤ (2 * (Real.exp 1) ^ (r - 1)) *
        (W * Δ ^ (r - 1)) := by
      exact mul_le_mul_of_nonneg_right hratio
        (mul_nonneg hW0 (pow_nonneg hΔ0 _))
    _ = 2 * W * (Real.exp 1 * Δ) ^ (r - 1) := by
      rw [mul_pow]
      ring

/-- Absolute convergence under the paper's exact hypothesis `e Δ < 1`. -/
theorem summable_absoluteClusterTerm_paper
    {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hq : Real.exp 1 * Δ < 1) :
    Summable (fun r : ℕ ↦ absoluteClusterTerm R hR a (r + 1)) := by
  let q : ℝ := Real.exp 1 * Δ
  have hq0 : 0 ≤ q := mul_nonneg (Real.exp_pos 1).le hΔ0
  have hqabs : |q| < 1 := by simpa [abs_of_nonneg hq0, q] using hq
  have hgeom : Summable (fun r : ℕ ↦ 2 * W * q ^ r) :=
    (summable_geometric_of_norm_lt_one (by
      simpa [Real.norm_eq_abs] using hqabs)).mul_left (2 * W)
  apply Summable.of_nonneg_of_le _ _ hgeom
  · intro r
    exact absoluteClusterTerm_nonneg R hR a ha (r + 1)
  · intro r
    simpa only [Nat.add_sub_cancel, q] using
      absoluteClusterTerm_le_paper_geometric R hR a ha hW hΔ hΔ0
        (show 1 ≤ r + 1 by omega)

/-- The exact paper tail constant.  The left side is the absolute cluster
sum over all degrees `r > N`. -/
theorem tsum_absoluteClusterTerm_tail_le_paper
    {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hqhalf : Real.exp 1 * Δ ≤ (1 / 2 : ℝ))
    (N : ℕ) :
    (∑' k : ℕ, absoluteClusterTerm R hR a (N + k + 1)) ≤
      4 * W * (Real.exp 1 * Δ) ^ N := by
  let q : ℝ := Real.exp 1 * Δ
  have hq0 : 0 ≤ q := mul_nonneg (Real.exp_pos 1).le hΔ0
  have hqhalf' : q ≤ (1 / 2 : ℝ) := by simpa only [q] using hqhalf
  have hqlt : q < 1 := lt_of_le_of_lt hqhalf' (by norm_num)
  have hW0 : 0 ≤ W :=
    (Finset.sum_nonneg fun x _ ↦ ha x).trans hW
  have hsummable := summable_absoluteClusterTerm_paper
    R hR a ha hW hΔ hΔ0 (by simpa only [q] using hqlt)
  have htailSummable : Summable (fun k : ℕ ↦
      absoluteClusterTerm R hR a (N + k + 1)) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).mpr hsummable
  let major : ℕ → ℝ := fun k ↦
    (2 * W * q ^ N) * (1 / 2 : ℝ) ^ k
  have hmajorSummable : Summable major :=
    (summable_geometric_of_norm_lt_one
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left (2 * W * q ^ N)
  have hgeomSummable : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  have hpoint (k : ℕ) :
      absoluteClusterTerm R hR a (N + k + 1) ≤ major k := by
    have hterm := absoluteClusterTerm_le_paper_geometric
      R hR a ha hW hΔ hΔ0 (show 1 ≤ N + k + 1 by omega)
    have hpow : q ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ hq0 hqhalf' k
    calc
      absoluteClusterTerm R hR a (N + k + 1) ≤
          2 * W * q ^ (N + k + 1 - 1) := by simpa only [q] using hterm
      _ = (2 * W * q ^ N) * q ^ k := by
        rw [show N + k + 1 - 1 = N + k by omega, pow_add]
        ring
      _ ≤ (2 * W * q ^ N) * (1 / 2 : ℝ) ^ k := by
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (by norm_num) hW0) (pow_nonneg hq0 N))
      _ = major k := rfl
  calc
    (∑' k : ℕ, absoluteClusterTerm R hR a (N + k + 1)) ≤
        ∑' k : ℕ, major k :=
      htailSummable.tsum_le_tsum hpoint hmajorSummable
    _ = (2 * W * q ^ N) * (1 - (1 / 2 : ℝ))⁻¹ := by
      change (∑' k : ℕ, (2 * W * q ^ N) * (1 / 2 : ℝ) ^ k) = _
      rw [hgeomSummable.tsum_mul_left,
        tsum_geometric_of_norm_lt_one
          (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)]
    _ = 4 * W * q ^ N := by ring
    _ = 4 * W * (Real.exp 1 * Δ) ^ N := by rfl

/-- Matching specialization of the sharp generic tail. -/
theorem abs_matchingClusterSeries_tail_le_paper
    {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ z : ℝ}
    (hE : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hqhalf : Real.exp 1 * (2 * |z| * s) ≤ (1 / 2 : ℝ))
    (N : ℕ) :
    |∑' k : ℕ,
        z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)| ≤
      4 * (|z| * (n : ℝ) * s) *
        (Real.exp 1 * (2 * |z| * s)) ^ N := by
  let f : ℕ → ℝ := fun k ↦
    z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)
  let g : ℕ → ℝ := fun k ↦
    absoluteClusterTerm matchingCellIncompatible
      matchingCellIncompatible_symmetric
      (fun p ↦ |matchingCellActivity E z p|) (N + k + 1)
  have hq : Real.exp 1 * (2 * |z| * s) < 1 :=
    lt_of_le_of_lt hqhalf (by norm_num)
  have hg0 := summable_absoluteClusterTerm_paper
    matchingCellIncompatible matchingCellIncompatible_symmetric
    (fun p ↦ |matchingCellActivity E z p|)
    (W := |z| * (n : ℝ) * s) (Δ := 2 * |z| * s)
    (fun p ↦ abs_nonneg _)
    (matchingTotalActivity_le hE z)
    (matchingNeighbourActivity_le hE z)
    (by positivity) hq
  have hg : Summable g := by
    simpa only [g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff N).mpr hg0
  have hfg (k : ℕ) : |f k| ≤ g k := by
    dsimp only [f, g]
    exact abs_scaled_matchingClusterCoefficient_le E z
  have hfnorm : Summable (fun k ↦ |f k|) := by
    apply hg.of_norm_bounded
    intro k
    simpa only [Real.norm_eq_abs, abs_abs] using hfg k
  calc
    |∑' k : ℕ,
        z ^ (N + k + 1) * matchingClusterCoefficient E (N + k + 1)| =
        ‖∑' k, f k‖ := by simp only [f, Real.norm_eq_abs]
    _ ≤ ∑' k, |f k| := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' k, g k := hfnorm.tsum_le_tsum hfg hg
    _ ≤ 4 * (|z| * (n : ℝ) * s) *
        (Real.exp 1 * (2 * |z| * s)) ^ N := by
      exact tsum_absoluteClusterTerm_tail_le_paper
        matchingCellIncompatible matchingCellIncompatible_symmetric
        (fun p ↦ |matchingCellActivity E z p|)
        (W := |z| * (n : ℝ) * s) (Δ := 2 * |z| * s)
        (fun p ↦ abs_nonneg _)
        (matchingTotalActivity_le hE z)
        (matchingNeighbourActivity_le hE z)
        (by positivity) hqhalf N

/-- The adaptive-cutoff cluster tail in exactly the form and with exactly
the constant stated in the paper. -/
theorem matchingClusterSeries_tail_le_adaptive_cutoff
    {n R : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 0 < n) (hs : 0 ≤ s)
    (hE : SmallLineNormConditions E s C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hqhalf : truncationRatio n s ≤ (1 / 2 : ℝ))
    (hqpow : (truncationRatio n s) ^ R ≤ ((n : ℝ)⁻¹) ^ 4) :
    |∑' k : ℕ,
        t⁻¹ ^ (R + k + 1) * matchingClusterCoefficient E (R + k + 1)| ≤
      8 * s * ((n : ℝ)⁻¹) ^ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hinv : t⁻¹ ≤ 2 / (n : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ ht0).2
    rw [show (2 / (n : ℝ)) * t = (2 * t) / (n : ℝ) by ring]
    exact (le_div_iff₀ hnR).2 (by nlinarith)
  have habsinv : |t⁻¹| ≤ 2 / (n : ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    exact hinv
  have hlocal : Real.exp 1 * (2 * |t⁻¹| * s) ≤
      truncationRatio n s := by
    unfold truncationRatio
    have hmul : |t⁻¹| * s ≤ (2 / (n : ℝ)) * s :=
      mul_le_mul_of_nonneg_right habsinv hs
    calc
      Real.exp 1 * (2 * |t⁻¹| * s) =
          2 * Real.exp 1 * (|t⁻¹| * s) := by ring
      _ ≤ 2 * Real.exp 1 * ((2 / (n : ℝ)) * s) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 4 * Real.exp 1 * s / (n : ℝ) := by ring
  have htail := abs_matchingClusterSeries_tail_le_paper hE hs
    (hlocal.trans hqhalf) R
  calc
    |∑' k : ℕ,
        t⁻¹ ^ (R + k + 1) * matchingClusterCoefficient E (R + k + 1)| ≤
      4 * (|t⁻¹| * (n : ℝ) * s) *
        (Real.exp 1 * (2 * |t⁻¹| * s)) ^ R := htail
    _ ≤ 4 * (2 / (n : ℝ) * (n : ℝ) * s) *
        (truncationRatio n s) ^ R := by
      gcongr
    _ ≤ 8 * s * ((n : ℝ)⁻¹) ^ 4 := by
      have hq0 : 0 ≤ (truncationRatio n s) ^ R := by
        unfold truncationRatio
        positivity
      have hfront : 4 * (2 / (n : ℝ) * (n : ℝ) * s) = 8 * s := by
        field_simp [hnR.ne']; ring
      rw [hfront]
      exact mul_le_mul_of_nonneg_left hqpow (by positivity)

/-- Literal absolute-value cluster truncation from the paper.  Unlike the
preceding signed-tail corollary, the left side is the sum of the absolute
cluster contributions themselves. -/
theorem absoluteMatchingClusterTerm_tail_le_adaptive_cutoff
    {n R : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 0 < n) (hs : 0 ≤ s)
    (hE : SmallLineNormConditions E s C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hqhalf : truncationRatio n s ≤ (1 / 2 : ℝ))
    (hqpow : (truncationRatio n s) ^ R ≤ ((n : ℝ)⁻¹) ^ 4) :
    (∑' k : ℕ,
        absoluteClusterTerm matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (fun p ↦ |matchingCellActivity E t⁻¹ p|) (R + k + 1)) ≤
      8 * s * ((n : ℝ)⁻¹) ^ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : 0 < t :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hinv : t⁻¹ ≤ 2 / (n : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ ht0).2
    rw [show (2 / (n : ℝ)) * t = (2 * t) / (n : ℝ) by ring]
    exact (le_div_iff₀ hnR).2 (by nlinarith)
  have habsinv : |t⁻¹| ≤ 2 / (n : ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    exact hinv
  have hlocal : Real.exp 1 * (2 * |t⁻¹| * s) ≤
      truncationRatio n s := by
    unfold truncationRatio
    have hmul : |t⁻¹| * s ≤ (2 / (n : ℝ)) * s :=
      mul_le_mul_of_nonneg_right habsinv hs
    calc
      Real.exp 1 * (2 * |t⁻¹| * s) =
          2 * Real.exp 1 * (|t⁻¹| * s) := by ring
      _ ≤ 2 * Real.exp 1 * ((2 / (n : ℝ)) * s) := by
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 4 * Real.exp 1 * s / (n : ℝ) := by ring
  have htail := tsum_absoluteClusterTerm_tail_le_paper
    matchingCellIncompatible matchingCellIncompatible_symmetric
    (fun p ↦ |matchingCellActivity E t⁻¹ p|)
    (W := |t⁻¹| * (n : ℝ) * s) (Δ := 2 * |t⁻¹| * s)
    (fun p ↦ abs_nonneg _)
    (matchingTotalActivity_le hE t⁻¹)
    (matchingNeighbourActivity_le hE t⁻¹)
    (by positivity) (hlocal.trans hqhalf) R
  calc
    (∑' k : ℕ,
        absoluteClusterTerm matchingCellIncompatible
          matchingCellIncompatible_symmetric
          (fun p ↦ |matchingCellActivity E t⁻¹ p|) (R + k + 1)) ≤
      4 * (|t⁻¹| * (n : ℝ) * s) *
        (Real.exp 1 * (2 * |t⁻¹| * s)) ^ R := htail
    _ ≤ 4 * (2 / (n : ℝ) * (n : ℝ) * s) *
        (truncationRatio n s) ^ R := by
      gcongr
    _ ≤ 8 * s * ((n : ℝ)⁻¹) ^ 4 := by
      have hfront : 4 * (2 / (n : ℝ) * (n : ℝ) * s) = 8 * s := by
        field_simp [hnR.ne']
        ring
      rw [hfront]
      exact mul_le_mul_of_nonneg_left hqpow (by positivity)

end LatinRectangles
