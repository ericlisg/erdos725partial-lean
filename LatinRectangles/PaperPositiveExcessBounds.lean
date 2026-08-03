import LatinRectangles.SharpPartitionWeight
import LatinRectangles.PositiveExcess
import LatinRectangles.TruncationParameters

/-!
# Literal positive-excess bounds from the paper

This module records the sharp fixed-degree/fixed-excess estimate and its
excess-one and higher-excess finite summations.  The normalization and
constants follow the displayed bounds in the paper.
-/

open scoped BigOperators Topology
open Asymptotics

namespace LatinRectangles

/-- The absolute connected contribution with the sharp partition-pair
weight replacing the earlier coarse majorant. -/
theorem connectedPartitionAbsoluteContribution_le_sharp {n r g : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (ht : 0 < t) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) :
    connectedPartitionAbsoluteContribution E t r g ≤
      t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
          ((2 * g).factorial : ℝ)) := by
  have hraw := connectedPartitionContractionWeight_le hE hs hC₀
    (r := r) (g := g)
  have hpair := normalized_partitionPairMobiusWeight_le_sharp r g
  rw [connectedPartitionAbsoluteContribution]
  calc
    t⁻¹ ^ r / (r.factorial : ℝ) *
        (∑ ρ : NoSingletonLabelPartition r,
          ∑ σ : NoSingletonLabelPartition r,
            if PartitionPairConnected ρ.1 σ.1 ∧
                incidenceExcess ρ.1 σ.1 = g then
              |(partitionMobius ρ.1 : ℝ) * (partitionMobius σ.1 : ℝ) *
                partitionContraction E ρ.1 σ.1|
            else 0) ≤
      t⁻¹ ^ r / (r.factorial : ℝ) *
        (((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
          partitionPairMobiusWeight r g) := by
      gcongr
    _ = t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (partitionPairMobiusWeight r g / (r.factorial : ℝ)) := by ring
    _ ≤ t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
          ((2 * g).factorial : ℝ)) := by
      gcongr

/-- Equation `fixed-rg-bound` in the paper, with `θ = s/t` and
`Λ₀ = C₀`. -/
theorem connectedPartitionAbsoluteContribution_le_paperFixedRG
    {n r g : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (hgr : g + 1 ≤ r)
    (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t) :
    connectedPartitionAbsoluteContribution E t r g ≤
      2 * C₀ * (s / t) ^ (r - g - 1) *
        ((8 * C₀ * (r : ℝ) ^ 3 / (n : ℝ)) ^ g /
          ((2 * g).factorial : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn)
  have ht0 : 0 < t := by nlinarith
  have hinv0 : 0 ≤ t⁻¹ := (inv_pos.mpr ht0).le
  have hinv : t⁻¹ ≤ 2 / (n : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ ht0).2
    rw [show 2 / (n : ℝ) * t = (2 * t) / (n : ℝ) by ring]
    apply (le_div_iff₀ hn0).2
    nlinarith
  have hpow := pow_le_pow_left₀ hinv0 hinv (g + 1)
  have hrdec : r = (r - g - 1) + (g + 1) := by omega
  have hinvpow : t⁻¹ ^ r =
      t⁻¹ ^ (r - g - 1) * t⁻¹ ^ (g + 1) := by
    calc
      t⁻¹ ^ r = t⁻¹ ^ ((r - g - 1) + (g + 1)) :=
        congrArg (fun m : ℕ ↦ t⁻¹ ^ m) hrdec
      _ = _ := by rw [pow_add]
  have hsharp := connectedPartitionAbsoluteContribution_le_sharp
    ht0 hE hs hC₀ (r := r) (g := g)
  calc
    connectedPartitionAbsoluteContribution E t r g ≤
      t⁻¹ ^ r * ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
          ((2 * g).factorial : ℝ)) := hsharp
    _ = t⁻¹ ^ (r - g - 1) * t⁻¹ ^ (g + 1) *
        ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
          ((2 * g).factorial : ℝ)) := by rw [hinvpow]
    _ ≤ t⁻¹ ^ (r - g - 1) * (2 / (n : ℝ)) ^ (g + 1) *
        ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
        (((4 : ℝ) * (r : ℝ) ^ 3) ^ g /
          ((2 * g).factorial : ℝ)) := by
      gcongr
    _ = 2 * C₀ * (s / t) ^ (r - g - 1) *
        ((8 * C₀ * (r : ℝ) ^ 3 / (n : ℝ)) ^ g /
          ((2 * g).factorial : ℝ)) := by
      have h248 : (2 : ℝ) ^ g * 4 ^ g = 8 ^ g := by
        rw [← mul_pow]
        norm_num
      rw [show t⁻¹ = 1 / t by simp]
      rw [pow_succ, pow_succ]
      simp only [div_pow, mul_pow, one_pow]
      field_simp
      calc
        (2 : ℝ) ^ g * s ^ (r - g - 1) * C₀ ^ g * C₀ * 4 ^ g *
            ((r : ℝ) ^ 3) ^ g =
          ((2 : ℝ) ^ g * 4 ^ g) *
            (s ^ (r - g - 1) * C₀ ^ g * C₀ * ((r : ℝ) ^ 3) ^ g) := by
              ring
        _ = s ^ (r - g - 1) * C₀ ^ g * C₀ * ((r : ℝ) ^ 3) ^ g *
            8 ^ g := by rw [h248]; ring

/-- The finite excess-one sum through degree `R`, parametrized by
`r = k+3`. -/
noncomputable def paperExcessOneContribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R - 2),
    connectedPartitionAbsoluteContribution E t (k + 3) 1

/-- A parameter-independent convergent series constant for the excess-one
sum.  Its ratio `1/16` is implied by the paper's truncation hypotheses. -/
noncomputable def paperExcessOneConstant (C₀ : ℝ) : ℝ :=
  8 * C₀ ^ 2 *
    ∑' k : ℕ, (((k + 3 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k)

theorem summable_paperExcessOneMajorant :
    Summable (fun k : ℕ ↦
      (((k + 3 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ)
    3 (r := (1 / 16 : ℝ)) (by norm_num)
  have hshift := (summable_nat_add_iff 3).2 h
  have hscaled := hshift.mul_left (((1 / 16 : ℝ) ^ 3)⁻¹)
  convert hscaled using 1
  funext k
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  norm_num
  ring

theorem paperExcessOneConstant_nonneg (C₀ : ℝ) :
    0 ≤ paperExcessOneConstant C₀ := by
  unfold paperExcessOneConstant
  apply mul_nonneg
  · positivity
  · exact tsum_nonneg fun k ↦ by positivity

/-- The truncation-ratio condition and `t ≥ n/2` imply the uniform small
activity inequality used in both positive-excess sums. -/
theorem theta_le_one_sixteenth_of_validTruncationParameters
    {n R : ℕ} {s t : ℝ} (hp : ValidTruncationParameters n s R)
    (ht : (n : ℝ) / 2 ≤ t) :
    s / t ≤ (1 / 16 : ℝ) := by
  have hn := hp.n_real_pos
  have ht0 := hp.t_pos ht
  have hinv := hp.inv_le_two_div_n ht
  have hq := hp.ratio_le_quarter
  have he : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hes : 2 * s ≤ Real.exp 1 * s :=
    mul_le_mul_of_nonneg_right he hp.s_nonneg
  have hratio : 2 * s / (n : ℝ) ≤ (1 / 16 : ℝ) := by
    apply (div_le_iff₀ hn).2
    have hq' := (div_le_iff₀ hn).mp hq
    unfold truncationRatio at hq'
    nlinarith
  rw [div_eq_mul_inv]
  calc
    s * t⁻¹ ≤ s * (2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv hp.s_nonneg
    _ = 2 * s / (n : ℝ) := by ring
    _ ≤ (1 / 16 : ℝ) := hratio

/-- Equation `excess-one-bound`, with an explicit admissible constant. -/
theorem paperExcessOneContribution_le {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hθ : s / t ≤ (1 / 16 : ℝ)) :
    paperExcessOneContribution E t R ≤
      paperExcessOneConstant C₀ * (s / t) / (n : ℝ) := by
  let θ : ℝ := s / t
  let A : ℝ := 8 * C₀ ^ 2 * θ / (n : ℝ)
  let u : ℕ → ℝ := fun k ↦
    (((k + 3 : ℕ) : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn)
  have ht0 : 0 < t := by nlinarith
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]
    positivity
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hu0 (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    positivity
  have husum : Summable u := by
    simpa only [u] using summable_paperExcessOneMajorant
  have hfibre (k : ℕ) :
      connectedPartitionAbsoluteContribution E t (k + 3) 1 ≤ A * u k := by
    have hfixed := connectedPartitionAbsoluteContribution_le_paperFixedRG
      hn (r := k + 3) (g := 1) (by omega) hE hs hC₀ ht
    have hθpow : θ ^ k ≤ (1 / 16 : ℝ) ^ k :=
      pow_le_pow_left₀ hθ0 (by simpa only [θ] using hθ) k
    calc
      connectedPartitionAbsoluteContribution E t (k + 3) 1 ≤
          2 * C₀ * θ ^ (k + 1) *
            ((8 * C₀ * (((k + 3 : ℕ) : ℝ)) ^ 3 / (n : ℝ)) /
              (2 : ℝ)) := by
        simpa only [θ, Nat.add_sub_cancel_left, Nat.factorial_two, Nat.cast_ofNat,
          pow_one] using hfixed
      _ = A * ((((k + 3 : ℕ) : ℝ)) ^ 3 * θ ^ k) := by
        unfold A
        rw [pow_succ]
        ring
      _ ≤ A * u k := by
        apply mul_le_mul_of_nonneg_left _ hA0
        unfold u
        exact mul_le_mul_of_nonneg_left hθpow (by positivity)
  unfold paperExcessOneContribution
  calc
    (∑ k ∈ Finset.range (R - 2),
        connectedPartitionAbsoluteContribution E t (k + 3) 1) ≤
      ∑ k ∈ Finset.range (R - 2), A * u k := by
        exact Finset.sum_le_sum fun k hk ↦ hfibre k
    _ = A * ∑ k ∈ Finset.range (R - 2), u k := by
      rw [Finset.mul_sum]
    _ ≤ A * ∑' k : ℕ, u k := by
      apply mul_le_mul_of_nonneg_left _ hA0
      exact Summable.sum_le_tsum (Finset.range (R - 2))
        (fun k hk ↦ hu0 k) husum
    _ = paperExcessOneConstant C₀ * (s / t) / (n : ℝ) := by
      unfold paperExcessOneConstant
      dsimp only [A, θ, u]
      ring

/-- The finite sector with `g ≥ 2`, parametrized by `r = k+4` and
`g = h+2`; the ranges are exactly `4 ≤ r ≤ R` and `2 ≤ g ≤ r-2`. -/
noncomputable def paperHigherExcessContribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R - 3),
    ∑ h ∈ Finset.range (k + 1),
      connectedPartitionAbsoluteContribution E t (k + 4) (h + 2)

/-- Equation `higher-excess-bound`, with the paper's explicit constant
`256 Λ₀³`. -/
theorem paperHigherExcessContribution_le {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (hE : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hθ : s / t ≤ 1)
    (hx : 8 * C₀ * (R : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 2 : ℝ)) :
    paperHigherExcessContribution E t R ≤
      256 * C₀ ^ 3 * (s / t) * (R : ℝ) ^ 7 / (n : ℝ) ^ 2 := by
  let θ : ℝ := s / t
  let x : ℝ := 8 * C₀ * (R : ℝ) ^ 3 / (n : ℝ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn)
  have ht0 : 0 < t := by nlinarith
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]
    positivity
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    positivity
  have hxhalf : x ≤ (1 / 2 : ℝ) := by simpa only [x] using hx
  have hxnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    linarith
  have hxsum : Summable (fun h : ℕ ↦ x ^ h) :=
    summable_geometric_of_norm_lt_one hxnorm
  have hpartial (m : ℕ) :
      (∑ h ∈ Finset.range m, x ^ h) ≤ 2 := by
    calc
      (∑ h ∈ Finset.range m, x ^ h) ≤ ∑' h : ℕ, x ^ h :=
        Summable.sum_le_tsum (Finset.range m)
          (fun h hh ↦ pow_nonneg hx0 h) hxsum
      _ = (1 - x)⁻¹ := tsum_geometric_of_norm_lt_one hxnorm
      _ ≤ 2 := by
        apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)).2
        nlinarith
  have hfibre (k h : ℕ) (hk : k ∈ Finset.range (R - 3))
      (hh : h ∈ Finset.range (k + 1)) :
      connectedPartitionAbsoluteContribution E t (k + 4) (h + 2) ≤
        2 * C₀ * θ * x ^ (h + 2) := by
    have hklt : k < R - 3 := Finset.mem_range.mp hk
    have hhlt : h < k + 1 := Finset.mem_range.mp hh
    have hrR : k + 4 ≤ R := by omega
    have hgr : h + 2 + 1 ≤ k + 4 := by omega
    have hfixed := connectedPartitionAbsoluteContribution_le_paperFixedRG
      hn hgr hE hs hC₀ ht
    let y : ℝ := 8 * C₀ * (((k + 4 : ℕ) : ℝ)) ^ 3 / (n : ℝ)
    have hy0 : 0 ≤ y := by
      dsimp only [y]
      positivity
    have hrpow : (((k + 4 : ℕ) : ℝ)) ^ 3 ≤ (R : ℝ) ^ 3 := by
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hrR) 3
    have hyx : y ≤ x := by
      dsimp only [y, x]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow
          (mul_nonneg (by norm_num) hC₀)) hn0.le
    have hypow : y ^ (h + 2) ≤ x ^ (h + 2) :=
      pow_le_pow_left₀ hy0 hyx (h + 2)
    have hexppos : 1 ≤ k + 4 - (h + 2) - 1 := by omega
    have hθpow : θ ^ (k + 4 - (h + 2) - 1) ≤ θ := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one hθ0 (by simpa only [θ] using hθ) hexppos)
    have hfact : (1 : ℝ) ≤ (((2 * (h + 2)).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (2 * (h + 2)))
    calc
      connectedPartitionAbsoluteContribution E t (k + 4) (h + 2) ≤
          2 * C₀ * θ ^ (k + 4 - (h + 2) - 1) *
            (y ^ (h + 2) / (((2 * (h + 2)).factorial : ℕ) : ℝ)) := by
        simpa only [θ, y] using hfixed
      _ ≤ 2 * C₀ * θ *
            (x ^ (h + 2) / (((2 * (h + 2)).factorial : ℕ) : ℝ)) := by
        gcongr
      _ ≤ 2 * C₀ * θ * x ^ (h + 2) := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg (by norm_num) hC₀) hθ0)
        exact div_le_self (pow_nonneg hx0 _) hfact
  have hinner (k : ℕ) (hk : k ∈ Finset.range (R - 3)) :
      (∑ h ∈ Finset.range (k + 1),
        connectedPartitionAbsoluteContribution E t (k + 4) (h + 2)) ≤
          4 * C₀ * θ * x ^ 2 := by
    have hfront0 : 0 ≤ 2 * C₀ * θ * x ^ 2 := by positivity
    calc
      (∑ h ∈ Finset.range (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 4) (h + 2)) ≤
        ∑ h ∈ Finset.range (k + 1), 2 * C₀ * θ * x ^ (h + 2) := by
          exact Finset.sum_le_sum fun h hh ↦ hfibre k h hk hh
      _ = (2 * C₀ * θ * x ^ 2) *
          ∑ h ∈ Finset.range (k + 1), x ^ h := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h hh
        rw [pow_add]
        ring
      _ ≤ (2 * C₀ * θ * x ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (hpartial (k + 1)) hfront0
      _ = 4 * C₀ * θ * x ^ 2 := by ring
  unfold paperHigherExcessContribution
  calc
    (∑ k ∈ Finset.range (R - 3),
        ∑ h ∈ Finset.range (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 4) (h + 2)) ≤
      ∑ k ∈ Finset.range (R - 3), 4 * C₀ * θ * x ^ 2 := by
        exact Finset.sum_le_sum fun k hk ↦ hinner k hk
    _ = (((R - 3 : ℕ) : ℝ)) * (4 * C₀ * θ * x ^ 2) := by simp
    _ ≤ (R : ℝ) * (4 * C₀ * θ * x ^ 2) := by
      apply mul_le_mul_of_nonneg_right _
      · positivity
      · exact_mod_cast Nat.sub_le R 3
    _ = 256 * C₀ ^ 3 * (s / t) * (R : ℝ) ^ 7 /
        (n : ℝ) ^ 2 := by
      dsimp only [θ, x]
      field_simp
      ring

theorem paperHigherExcessContribution_nonneg {n R : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ paperHigherExcessContribution E t R := by
  unfold paperHigherExcessContribution
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro h hh
  exact connectedPartitionAbsoluteContribution_nonneg E ht (k + 4) (h + 2)

/-- Abstract final step in the paper's higher-excess estimate: a nonnegative
quantity bounded by `C δₙ θₙ`, with `δₙ → 0`, is little-o of `θₙ`.
This formulation handles zero values of `θₙ` without division. -/
theorem isLittleO_of_nonneg_le_vanishing_mul
    (H θ δ : ℕ → ℝ) (C : ℝ)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hδ0 : ∀ᶠ n in Filter.atTop, 0 ≤ δ n)
    (hH0 : ∀ᶠ n in Filter.atTop, 0 ≤ H n)
    (hθ0 : ∀ᶠ n in Filter.atTop, 0 ≤ θ n)
    (hbound : ∀ᶠ n in Filter.atTop, H n ≤ (C * δ n) * θ n) :
    H =o[Filter.atTop] θ := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hCδ : Filter.Tendsto (fun n ↦ C * δ n) Filter.atTop (𝓝 0) := by
    simpa using hδ.const_mul C
  have hsmall : ∀ᶠ n in Filter.atTop, C * δ n < c :=
    (tendsto_order.mp hCδ).2 c hc
  filter_upwards [hδ0, hH0, hθ0, hbound, hsmall] with n hnδ hnH hnθ hnBound hnSmall
  rw [Real.norm_eq_abs, abs_of_nonneg hnH,
    Real.norm_eq_abs, abs_of_nonneg hnθ]
  exact hnBound.trans
    (mul_le_mul_of_nonneg_right hnSmall.le hnθ)

/-- The uniform little-o conclusion in `higher-excess-bound`.  The single
eventual hypothesis lists exactly the finite assumptions needed to apply
`paperHigherExcessContribution_le` at each dimension. -/
theorem paperHigherExcessContribution_isLittleO
    (R : ℕ → ℕ)
    (E : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (s t : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hR : Filter.Tendsto
      (fun n ↦ (R n : ℝ) ^ 7 / (n : ℝ)) Filter.atTop (𝓝 0))
    (hdata : ∀ᶠ n in Filter.atTop,
      1 ≤ n ∧ SmallLineNormConditions (E n) (s n) C₀ ∧
      0 ≤ s n ∧ (n : ℝ) / 2 ≤ t n ∧ s n / t n ≤ 1 ∧
      8 * C₀ * (R n : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 2 : ℝ)) :
    (fun n ↦ paperHigherExcessContribution (E n) (t n) (R n))
      =o[Filter.atTop] (fun n ↦ (s n / t n) / (n : ℝ)) := by
  let δ : ℕ → ℝ := fun n ↦ (R n : ℝ) ^ 7 / (n : ℝ)
  let θ : ℕ → ℝ := fun n ↦ (s n / t n) / (n : ℝ)
  let H : ℕ → ℝ := fun n ↦
    paperHigherExcessContribution (E n) (t n) (R n)
  have hδ0 : ∀ᶠ n in Filter.atTop, 0 ≤ δ n := by
    filter_upwards [hdata] with n hn
    dsimp only [δ]
    positivity
  have hH0 : ∀ᶠ n in Filter.atTop, 0 ≤ H n := by
    filter_upwards [hdata] with n hn
    rcases hn with ⟨hn1, hEn, hsn, htn, hθn, hxn⟩
    dsimp only [H]
    apply paperHigherExcessContribution_nonneg
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn1)
    nlinarith
  have hθ0 : ∀ᶠ n in Filter.atTop, 0 ≤ θ n := by
    filter_upwards [hdata] with n hn
    rcases hn with ⟨hn1, hEn, hsn, htn, hθn, hxn⟩
    dsimp only [θ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn1)
    have ht0 : (0 : ℝ) < t n := by nlinarith
    positivity
  have hbound : ∀ᶠ n in Filter.atTop,
      H n ≤ ((256 * C₀ ^ 3) * δ n) * θ n := by
    filter_upwards [hdata] with n hn
    rcases hn with ⟨hn1, hEn, hsn, htn, hθn, hxn⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega) hn1)
    have hfinite := paperHigherExcessContribution_le hn1 hEn hsn hC₀
      htn hθn hxn
    dsimp only [H, δ, θ]
    calc
      paperHigherExcessContribution (E n) (t n) (R n) ≤
          256 * C₀ ^ 3 * (s n / t n) * (R n : ℝ) ^ 7 /
            (n : ℝ) ^ 2 := hfinite
      _ = ((256 * C₀ ^ 3) * ((R n : ℝ) ^ 7 / (n : ℝ))) *
          ((s n / t n) / (n : ℝ)) := by
        field_simp
  have hlittle := isLittleO_of_nonneg_le_vanishing_mul H θ δ
    (256 * C₀ ^ 3) (by simpa only [δ] using hR) hδ0 hH0 hθ0 hbound
  simpa only [H, θ] using hlittle

end LatinRectangles
