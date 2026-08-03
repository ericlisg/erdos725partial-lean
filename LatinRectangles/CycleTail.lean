import LatinRectangles.CycleSeries
import LatinRectangles.TruncationParameters

/-!
# Determinant-cycle tails

The nonnegative Gram spectrum makes the determinant cycle series a
geometrically dominated positive series.  The first spectral moment is
then bounded by the Frobenius estimate `frobenius_sq_le_entry_mul_line`.
-/

open scoped BigOperators

namespace LatinRectangles

theorem permanentCycleSeriesTerm_nonneg {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (_ht : 0 < t) (m : ℕ) :
    0 ≤ permanentCycleSeriesTerm E t m := by
  unfold permanentCycleSeriesTerm
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  exact div_nonneg
    (pow_nonneg (div_nonneg (permanentGramEigenvalue_nonneg E i)
      (sq_nonneg t)) (m + 1)) (by positivity)

/-- Pointwise geometric domination of a determinant-cycle term. -/
theorem permanentCycleSeriesTerm_le_geometric {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t ρ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hC₀ : 0 ≤ C₀) (ht : 0 < t)
    (hρ0 : 0 ≤ ρ) (hρ : s ^ 2 / t ^ 2 ≤ ρ) (m : ℕ) :
    permanentCycleSeriesTerm E t m ≤
      (C₀ * (n : ℝ) * s / (2 * t ^ 2)) * ρ ^ m := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  let a : Fin n → ℝ := fun i ↦ permanentGramEigenvalue E i / t ^ 2
  have ha0 (i : Fin n) : 0 ≤ a i :=
    div_nonneg (permanentGramEigenvalue_nonneg E i) ht2.le
  have haρ (i : Fin n) : a i ≤ ρ := by
    exact (div_le_div_of_nonneg_right (permanentGramEigenvalue_le h hs i)
      ht2.le).trans hρ
  have hterm (i : Fin n) :
      a i ^ (m + 1) / (m + 1 : ℝ) ≤ a i * ρ ^ m := by
    calc
      a i ^ (m + 1) / (m + 1 : ℝ) ≤ a i ^ (m + 1) := by
        exact div_le_self (pow_nonneg (ha0 i) _) (by norm_num)
      _ = a i * a i ^ m := by rw [pow_succ']
      _ ≤ a i * ρ ^ m := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (ha0 i) (haρ i) m) (ha0 i)
  have hsum : ∑ i : Fin n, a i ≤ C₀ * (n : ℝ) * s / t ^ 2 := by
    calc
      (∑ i : Fin n, a i) =
          (∑ i, permanentGramEigenvalue E i) / t ^ 2 := by
            unfold a
            rw [Finset.sum_div]
      _ = (∑ i, ∑ j, E i j ^ 2) / t ^ 2 := by
            rw [sum_permanentGramEigenvalue_eq_frobenius_sq]
      _ ≤ C₀ * (n : ℝ) * s / t ^ 2 := by
            exact div_le_div_of_nonneg_right
              (frobenius_sq_le_entry_mul_line h hC₀) ht2.le
  unfold permanentCycleSeriesTerm
  change (1 / 2 : ℝ) * ∑ i : Fin n,
      a i ^ (m + 1) / (m + 1 : ℝ) ≤ _
  calc
    (1 / 2 : ℝ) * ∑ i : Fin n,
        a i ^ (m + 1) / (m + 1 : ℝ) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, a i * ρ ^ m := by
        gcongr with i
        exact hterm i
    _ = ((∑ i : Fin n, a i) / 2) * ρ ^ m := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ (C₀ * (n : ℝ) * s / (2 * t ^ 2)) * ρ ^ m := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0 m)
        calc
          (∑ i : Fin n, a i) / 2 ≤
              (C₀ * (n : ℝ) * s / t ^ 2) / 2 := by gcongr
          _ = C₀ * (n : ℝ) * s / (2 * t ^ 2) := by ring

/-- Infinite determinant-cycle tail under a scalar spectral-radius
majorant. -/
theorem tsum_permanentCycleSeriesTerm_tail_le {n N : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t ρ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hC₀ : 0 ≤ C₀) (ht : 0 < t)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ : s ^ 2 / t ^ 2 ≤ ρ) :
    |∑' k : ℕ, permanentCycleSeriesTerm E t (N + k)| ≤
      (C₀ * (n : ℝ) * s / (2 * t ^ 2)) * ρ ^ N / (1 - ρ) := by
  let C : ℝ := C₀ * (n : ℝ) * s / (2 * t ^ 2)
  let f : ℕ → ℝ := fun k ↦ permanentCycleSeriesTerm E t (N + k)
  let g : ℕ → ℝ := fun k ↦ C * ρ ^ (N + k)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hf0 (k : ℕ) : 0 ≤ f k := by
    exact permanentCycleSeriesTerm_nonneg E ht (N + k)
  have hfg (k : ℕ) : f k ≤ g k := by
    dsimp only [f, g]
    have hb := permanentCycleSeriesTerm_le_geometric
      h hs hC₀ ht hρ0 hρ (N + k)
    simpa only [C] using hb
  have hgeom := hasSum_geometric_of_lt_one hρ0 hρ1
  have hgHas : HasSum g (C * ρ ^ N * (1 - ρ)⁻¹) := by
    have hscaled := hgeom.mul_left (C * ρ ^ N)
    convert hscaled using 1
    · funext k
      dsimp only [g]
      rw [pow_add]
      ring
  have hfsum : Summable f := by
    apply hgHas.summable.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k)]
    exact hfg k
  calc
    |∑' k : ℕ, permanentCycleSeriesTerm E t (N + k)| =
        ∑' k, f k := by
          rw [abs_of_nonneg (tsum_nonneg hf0)]
    _ ≤ ∑' k, g k := hfsum.tsum_le_tsum hfg hgHas.summable
    _ = C * ρ ^ N * (1 - ρ)⁻¹ := hgHas.tsum_eq
    _ = (C₀ * (n : ℝ) * s / (2 * t ^ 2)) * ρ ^ N / (1 - ρ) := by
      dsimp only [C]
      rw [div_eq_mul_inv]
      ring

/-- On the upper Gamma event, valid truncation parameters put the squared
spectral radius well inside the disk of convergence. -/
theorem cycleRadius_le_one_div_256 {n R : ℕ}
    {s t : ℝ} (hp : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    s ^ 2 / t ^ 2 ≤ (1 / 256 : ℝ) := by
  have ht0 := hp.t_pos ht
  have hsixteen : 16 * s ≤ t := by
    have h32 := hp.thirtyTwo_mul_s_le_n
    nlinarith
  have hsle : s ≤ t / 16 := by linarith
  have htdiv0 : 0 ≤ t / 16 := by positivity
  have hsquare : s ^ 2 ≤ (t / 16) ^ 2 :=
    (sq_le_sq₀ hp.s_nonneg htdiv0).mpr hsle
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  apply (div_le_iff₀ ht2).2
  nlinarith

/-- The squared cycle radius is bounded by the square of the paper's
dimensionless truncation ratio. -/
theorem cycleRadius_le_truncationRatio_sq {n R : ℕ}
    {s t : ℝ} (hp : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    s ^ 2 / t ^ 2 ≤ (truncationRatio n s) ^ 2 := by
  have ht0 := hp.t_pos ht
  have hinv := hp.inv_le_two_div_n ht
  have hn := hp.n_real_pos
  have hsInv : s * t⁻¹ ≤ s * (2 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hinv hp.s_nonneg
  have hright0 : 0 ≤ s * (2 / (n : ℝ)) :=
    mul_nonneg hp.s_nonneg (div_nonneg (by norm_num) hn.le)
  have hratioBase : s * (2 / (n : ℝ)) ≤ truncationRatio n s := by
    unfold truncationRatio
    have hx0 : 0 ≤ s / (n : ℝ) := div_nonneg hp.s_nonneg hn.le
    have he : (2 : ℝ) ≤ 4 * Real.exp 1 := by
      nlinarith [Real.exp_one_gt_two]
    have hmul := mul_le_mul_of_nonneg_right he hx0
    convert hmul using 1 <;> ring
  have hratio0 := hp.ratio_nonneg
  calc
    s ^ 2 / t ^ 2 = (s * t⁻¹) ^ 2 := by
      field_simp [ne_of_gt ht0]
    _ ≤ (s * (2 / (n : ℝ))) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hp.s_nonneg (inv_pos.mpr ht0).le)
        hright0).mpr hsInv
    _ ≤ (truncationRatio n s) ^ 2 :=
      (sq_le_sq₀ hright0 hratio0).mpr hratioBase

/-- The defining `q^R ≤ n⁻⁴` condition implies the weaker power
bound needed after losing one degree to the floor `R/2`. -/
theorem truncationRatio_pow_pred_le_inv {n R : ℕ} {s : ℝ}
    (hp : ValidTruncationParameters n s R) :
    (truncationRatio n s) ^ (R - 1) ≤ (n : ℝ)⁻¹ := by
  let q : ℝ := truncationRatio n s
  have hn := hp.n_real_pos
  have hninv0 : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hn).le
  have hninv1 : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn).mpr (by
    exact_mod_cast (show 1 ≤ n from le_trans (by norm_num) hp.n_ge_two))
  have hq0 : 0 ≤ q := hp.ratio_nonneg
  have hq1 : q ≤ 1 := hp.ratio_le_quarter.trans (by norm_num)
  have hRpred : 2 ≤ R - 1 := by
    have := hp.R_ge_three
    omega
  by_cases hsmall : q ≤ ((n : ℝ)⁻¹) ^ 3
  · calc
      q ^ (R - 1) ≤ q ^ 2 :=
        pow_le_pow_of_le_one hq0 hq1 hRpred
      _ ≤ (((n : ℝ)⁻¹) ^ 3) ^ 2 :=
        pow_le_pow_left₀ hq0 hsmall 2
      _ = ((n : ℝ)⁻¹) ^ 6 := by rw [← pow_mul]
      _ ≤ (n : ℝ)⁻¹ := by
        simpa only [pow_one] using
          (pow_le_pow_of_le_one hninv0 hninv1 (by norm_num : 1 ≤ 6))
  · have hqpos : 0 < q :=
      (pow_pos (inv_pos.mpr hn) 3).trans (lt_of_not_ge hsmall)
    have hR : R - 1 + 1 = R := Nat.sub_add_cancel (by
      have := hp.R_ge_three
      omega)
    have hlower : ((n : ℝ)⁻¹) ^ 4 ≤ (n : ℝ)⁻¹ * q := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hsmall))
        hninv0
      calc
        ((n : ℝ)⁻¹) ^ 4 =
            (n : ℝ)⁻¹ * ((n : ℝ)⁻¹) ^ 3 := by ring
        _ ≤ (n : ℝ)⁻¹ * q := hmul
    have hmul : q ^ (R - 1) * q ≤ (n : ℝ)⁻¹ * q := by
      calc
        q ^ (R - 1) * q = q ^ R := by rw [← pow_succ, hR]
        _ ≤ ((n : ℝ)⁻¹) ^ 4 := hp.ratio_pow_le
        _ ≤ (n : ℝ)⁻¹ * q := hlower
    exact le_of_mul_le_mul_right hmul hqpos

/-- The exact floor-indexed cycle radius power needed after a cluster
cutoff at degree `R`. -/
theorem cycleRadius_pow_half_le_inv {n R : ℕ}
    {s t : ℝ} (hp : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    (s ^ 2 / t ^ 2) ^ (R / 2) ≤ (n : ℝ)⁻¹ := by
  let q : ℝ := truncationRatio n s
  have hρq := cycleRadius_le_truncationRatio_sq hp ht
  have hq0 : 0 ≤ q := hp.ratio_nonneg
  have hq1 : q ≤ 1 := hp.ratio_le_quarter.trans (by norm_num)
  have hfloor : R - 1 ≤ 2 * (R / 2) := by omega
  calc
    (s ^ 2 / t ^ 2) ^ (R / 2) ≤ (q ^ 2) ^ (R / 2) := by
      exact pow_le_pow_left₀ (by positivity) hρq (R / 2)
    _ = q ^ (2 * (R / 2)) := by rw [pow_mul]
    _ ≤ q ^ (R - 1) := pow_le_pow_of_le_one hq0 hq1 hfloor
    _ ≤ (n : ℝ)⁻¹ := truncationRatio_pow_pred_le_inv hp

/-- A finite `C₀ s / n²` cycle-tail estimate.  The additional power
hypothesis is explicit and isolated; it is the exact scalar condition
needed to turn the geometric tail at the truncation order `R` into the
paper's error scale. -/
theorem tsum_permanentCycleSeriesTerm_tail_le_valid {n R N : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hcyclePow : (s ^ 2 / t ^ 2) ^ N ≤ (n : ℝ)⁻¹) :
    |∑' k : ℕ, permanentCycleSeriesTerm E t (N + k)| ≤
      4 * C₀ * s / (n : ℝ) ^ 2 := by
  let ρ : ℝ := s ^ 2 / t ^ 2
  let C : ℝ := C₀ * (n : ℝ) * s / (2 * t ^ 2)
  have hn := hp.n_real_pos
  have ht0 := hp.t_pos ht
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]
    positivity
  have hρhalf : ρ ≤ (1 / 2 : ℝ) := by
    exact (cycleRadius_le_one_div_256 hp ht).trans (by norm_num)
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρhalf (by norm_num)
  have htail := tsum_permanentCycleSeriesTerm_tail_le
    (N := N) hE hp.s_nonneg hC₀ ht0 hρ0 hρ1 (le_refl ρ)
  have htsq : ((n : ℝ) / 2) ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (by positivity) ht0.le).mpr ht
  have hratio : (n : ℝ) / (2 * t ^ 2) ≤ 2 / (n : ℝ) := by
    have hden : 0 < 2 * t ^ 2 := by positivity
    apply (div_le_iff₀ hden).2
    rw [show (2 / (n : ℝ)) * (2 * t ^ 2) =
        (4 * t ^ 2) / (n : ℝ) by ring]
    apply (le_div_iff₀ hn).2
    nlinarith
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hC₀ (by positivity)) hp.s_nonneg)
      (by positivity)
  have hCbound : C ≤ 2 * C₀ * s / (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hratio
      (mul_nonneg hC₀ hp.s_nonneg)
    dsimp only [C]
    convert hmul using 1 <;> ring
  have hpow0 : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  have hninv0 : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hn).le
  have hCpow : C * ρ ^ N ≤
      (2 * C₀ * s / (n : ℝ)) * (n : ℝ)⁻¹ := by
    exact mul_le_mul hCbound (by simpa only [ρ] using hcyclePow)
      hpow0
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀) hp.s_nonneg)
        hn.le)
  have hdenInv : (1 - ρ)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hρ1)).2
    nlinarith
  calc
    |∑' k : ℕ, permanentCycleSeriesTerm E t (N + k)| ≤
        C * ρ ^ N / (1 - ρ) := by simpa only [C, ρ] using htail
    _ = (C * ρ ^ N) * (1 - ρ)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ ((2 * C₀ * s / (n : ℝ)) * (n : ℝ)⁻¹) * 2 := by
      exact mul_le_mul hCpow hdenInv
        (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le))
        (mul_nonneg
          (div_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hC₀) hp.s_nonneg) hn.le)
          hninv0)
    _ = 4 * C₀ * s / (n : ℝ) ^ 2 := by
      field_simp [ne_of_gt hn]
      ring

/-- Exact paper indexing: after truncating cluster degree at `R`, the
determinant-cycle tail begins with cycle length greater than `R`, hence at
series index `R / 2`. -/
theorem tsum_permanentCycleSeriesTerm_tail_le_clusterCutoff {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t) :
    |∑' k : ℕ,
        permanentCycleSeriesTerm E t (R / 2 + k)| ≤
      4 * C₀ * s / (n : ℝ) ^ 2 := by
  exact tsum_permanentCycleSeriesTerm_tail_le_valid (N := R / 2)
    hp hE hC₀ ht (cycleRadius_pow_half_le_inv hp ht)

end LatinRectangles
