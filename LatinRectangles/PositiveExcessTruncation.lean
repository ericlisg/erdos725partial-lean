import LatinRectangles.PositiveExcess
import LatinRectangles.TruncationParameters

/-!
# Finite positive-excess truncation

This file sums the absolute connected contributions with positive incidence
excess.  The structurally possible range is `1 ≤ g ≤ r - 2`; it is written
as `r = k + 3`, `1 ≤ g ≤ k + 1` so that the final comparison is directly
with a single convergent polynomial-geometric series.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Absolute positive-excess contribution through cluster degree `R`.
The parametrisation includes exactly `3 ≤ r ≤ R` and `1 ≤ g ≤ r - 2`.
The omitted degrees `r = 1,2` have an empty positive-excess range. -/
noncomputable def positiveExcessTruncatedContribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (R : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R - 2),
    ∑ g ∈ Finset.Icc 1 (k + 1),
      connectedPartitionAbsoluteContribution E t (k + 3) g

/-- A universal polynomial-geometric majorant.  Its numerical factor is
independent of `n,s,R`; only the harmless line-norm constant remains. -/
noncomputable def positiveExcessTruncationConstant (C₀ : ℝ) : ℝ :=
  (max 1 C₀) ^ 2 * (36 : ℝ) ^ 3 *
    ∑' k : ℕ, (((k + 4 : ℕ) : ℝ) ^ 6 * (9 / 10 : ℝ) ^ k)

theorem summable_positiveExcessTruncationMajorant :
    Summable (fun k : ℕ ↦
      (((k + 4 : ℕ) : ℝ) ^ 6 * (9 / 10 : ℝ) ^ k)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ)
    6 (r := (9 / 10 : ℝ)) (by norm_num)
  have hshift := (summable_nat_add_iff 4).2 h
  have hscaled := hshift.mul_left (((9 / 10 : ℝ) ^ 4)⁻¹)
  convert hscaled using 1
  funext k
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  norm_num
  ring

theorem positiveExcessTruncationConstant_nonneg (C₀ : ℝ) :
    0 ≤ positiveExcessTruncationConstant C₀ := by
  unfold positiveExcessTruncationConstant
  positivity

private theorem positiveExcess_algebra {n r g : ℕ} {s M : ℝ}
    (hn : (0 : ℝ) < n) (hg : 1 ≤ g) (hgr : g ≤ r - 2) :
    (2 / (n : ℝ)) ^ r *
          ((n : ℝ) * s ^ (r - g - 1) * M ^ (g + 1)) *
          (((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
            (r : ℝ) ^ (3 * g)) =
      (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
        ((r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2)) *
        (36 * M * (r : ℝ) ^ 3 / (n : ℝ)) ^ (g - 1) *
        (36 * s / (n : ℝ)) ^ (r - g - 2) := by
  have hrdec : r = (r - g - 2) + (g - 1) + 3 := by omega
  have hsdec : r - g - 1 = (r - g - 2) + 1 := by omega
  have hgdec : g + 1 = (g - 1) + 2 := by omega
  have h3g : 3 * g = 3 * (g - 1) + 3 := by omega
  have htwo : (2 / (n : ℝ)) ^ r =
      (2 / (n : ℝ)) ^ (r - g - 2) *
        (2 / (n : ℝ)) ^ (g - 1) * (2 / (n : ℝ)) ^ 3 := by
    calc
      (2 / (n : ℝ)) ^ r =
          (2 / (n : ℝ)) ^ ((r - g - 2) + (g - 1) + 3) :=
        congrArg (fun m : ℕ ↦ (2 / (n : ℝ)) ^ m) hrdec
      _ = _ := by rw [pow_add, pow_add]
  have heighteen : (18 : ℝ) ^ r =
      (18 : ℝ) ^ (r - g - 2) *
        (18 : ℝ) ^ (g - 1) * (18 : ℝ) ^ 3 := by
    calc
      (18 : ℝ) ^ r =
          (18 : ℝ) ^ ((r - g - 2) + (g - 1) + 3) :=
        congrArg (fun m : ℕ ↦ (18 : ℝ) ^ m) hrdec
      _ = _ := by rw [pow_add, pow_add]
  have h36left : (36 : ℝ) ^ (r - g - 2) =
      2 ^ (r - g - 2) * 18 ^ (r - g - 2) := by
    rw [← mul_pow]
    norm_num
  have h36right : (36 : ℝ) ^ (g - 1) =
      2 ^ (g - 1) * 18 ^ (g - 1) := by
    rw [← mul_pow]
    norm_num
  rw [hsdec, hgdec, h3g, htwo, heighteen]
  simp only [pow_add, pow_one, mul_pow, div_pow]
  field_simp [ne_of_gt hn]
  rw [h36left, h36right]
  ring

private theorem thirtySix_mul_s_div_n_le {n R : ℕ} {s : ℝ}
    (hp : ValidTruncationParameters n s R) :
    36 * s / (n : ℝ) ≤ (9 / 10 : ℝ) := by
  have hn := hp.n_real_pos
  have hratio := (div_le_iff₀ hn).mp hp.ratio_le_quarter
  unfold truncationRatio at hratio
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 :=
    (by norm_num : (5 / 2 : ℝ) ≤ 2.7182818283).trans
      Real.exp_one_gt_d9.le
  have hes : (5 / 2 : ℝ) * s ≤ Real.exp 1 * s :=
    mul_le_mul_of_nonneg_right he hp.s_nonneg
  apply (div_le_iff₀ hn).2
  nlinarith

private theorem positiveExcess_fixed_fibre_le {n R r g : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hthreshold : 72 * max 1 C₀ * (R : ℝ) ^ 3 ≤ (n : ℝ))
    (hr : 1 ≤ r) (hrR : r ≤ R) (hg : 1 ≤ g) (hgr : g ≤ r - 2) :
    connectedPartitionAbsoluteContribution E t r g ≤
      (s / (n : ℝ) ^ 2) *
        ((max 1 C₀) ^ 2 * (36 : ℝ) ^ 3) *
        (((r + 1 : ℕ) : ℝ) ^ 5 * (9 / 10 : ℝ) ^ (r - 3)) := by
  let M : ℝ := max 1 C₀
  have hn := hp.n_real_pos
  have ht0 := hp.t_pos ht
  have hinv0 : 0 ≤ t⁻¹ := (inv_pos.mpr ht0).le
  have htwo0 : 0 ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) hn.le
  have hinv := hp.inv_le_two_div_n ht
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    exact le_trans (by norm_num) (le_max_left 1 C₀)
  have hC₀M : C₀ ≤ M := by
    dsimp only [M]
    exact le_max_right 1 C₀
  have hrreal0 : 0 ≤ (r : ℝ) := by positivity
  have hrRreal : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
  have hrpow : (r : ℝ) ^ 3 ≤ (R : ℝ) ^ 3 :=
    pow_le_pow_left₀ hrreal0 hrRreal 3
  have hthreshold' : 72 * M * (r : ℝ) ^ 3 ≤ (n : ℝ) := by
    exact (mul_le_mul_of_nonneg_left hrpow
      (mul_nonneg (by norm_num) hM0)).trans hthreshold
  have hhalf : 36 * M * (r : ℝ) ^ 3 / (n : ℝ) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hn).2
    nlinarith
  have hratio := thirtySix_mul_s_div_n_le hp
  have hratio0 : 0 ≤ 36 * s / (n : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hp.s_nonneg) hn.le
  have hhalf0 : 0 ≤ 36 * M * (r : ℝ) ^ 3 / (n : ℝ) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity)) hn.le
  have hraw := connectedPartitionAbsoluteContribution_le hr ht0 hE
    hp.s_nonneg hC₀ (g := g)
  calc
    connectedPartitionAbsoluteContribution E t r g ≤
        t⁻¹ ^ r *
          ((n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1)) *
          (((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
            (r : ℝ) ^ (3 * g)) := hraw
    _ ≤ (2 / (n : ℝ)) ^ r *
          ((n : ℝ) * s ^ (r - g - 1) * M ^ (g + 1)) *
          (((r + 1 : ℕ) : ℝ) ^ 2 * (18 : ℝ) ^ r *
            (r : ℝ) ^ (3 * g)) := by
      have hInvPow := pow_le_pow_left₀ hinv0 hinv r
      have hMPow := pow_le_pow_left₀ hC₀ hC₀M (g + 1)
      have hbase0 : 0 ≤ (n : ℝ) * s ^ (r - g - 1) :=
        mul_nonneg hn.le (pow_nonneg hp.s_nonneg _)
      have hmiddle := mul_le_mul_of_nonneg_left hMPow hbase0
      have hmiddle0 :
          0 ≤ (n : ℝ) * s ^ (r - g - 1) * C₀ ^ (g + 1) :=
        mul_nonneg hbase0 (pow_nonneg hC₀ _)
      have hprod := mul_le_mul hInvPow hmiddle hmiddle0
        (pow_nonneg htwo0 r)
      exact mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
          ((r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2)) *
          (36 * M * (r : ℝ) ^ 3 / (n : ℝ)) ^ (g - 1) *
          (36 * s / (n : ℝ)) ^ (r - g - 2) :=
      positiveExcess_algebra hn hg hgr
    _ ≤ (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
          ((r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2)) *
          (1 / 2 : ℝ) ^ (g - 1) *
          (9 / 10 : ℝ) ^ (r - g - 2) := by
      have hHalfPow := pow_le_pow_left₀ hhalf0 hhalf (g - 1)
      have hRatioPow := pow_le_pow_left₀ hratio0 hratio (r - g - 2)
      have hprod := mul_le_mul hHalfPow hRatioPow
        (pow_nonneg hratio0 _) (pow_nonneg (by norm_num) _)
      have hsdiv0 : 0 ≤ s / (n : ℝ) ^ 2 :=
        div_nonneg hp.s_nonneg (sq_nonneg _)
      have hfront0 : 0 ≤
          (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
            ((r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2)) := by
        exact mul_nonneg
          (mul_nonneg hsdiv0
            (mul_nonneg (sq_nonneg M) (pow_nonneg (by norm_num) 3)))
          (mul_nonneg (pow_nonneg hrreal0 3) (sq_nonneg _))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hfront0
    _ ≤ (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
          (((r + 1 : ℕ) : ℝ) ^ 5 *
            (9 / 10 : ℝ) ^ (r - 3)) := by
      have hhalfNine : (1 / 2 : ℝ) ^ (g - 1) ≤
          (9 / 10 : ℝ) ^ (g - 1) := by
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) (g - 1)
      have hexp : (g - 1) + (r - g - 2) = r - 3 := by omega
      have hrpow' : (r : ℝ) ^ 3 ≤ (((r + 1 : ℕ) : ℝ)) ^ 3 := by
        norm_num only [Nat.cast_add, Nat.cast_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc
        (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
              ((r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2)) *
              (1 / 2 : ℝ) ^ (g - 1) *
              (9 / 10 : ℝ) ^ (r - g - 2) ≤
            (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
              (((r + 1 : ℕ) : ℝ) ^ 3 *
                (((r + 1 : ℕ) : ℝ) ^ 2) *
              (9 / 10 : ℝ) ^ (g - 1) *
              (9 / 10 : ℝ) ^ (r - g - 2)) := by
          have hpoly : (r : ℝ) ^ 3 * (((r + 1 : ℕ) : ℝ) ^ 2) ≤
              (((r + 1 : ℕ) : ℝ) ^ 3) *
                (((r + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hrpow' (by positivity)
          have hgeom : (1 / 2 : ℝ) ^ (g - 1) *
                (9 / 10 : ℝ) ^ (r - g - 2) ≤
              (9 / 10 : ℝ) ^ (g - 1) *
                (9 / 10 : ℝ) ^ (r - g - 2) :=
            mul_le_mul_of_nonneg_right hhalfNine (by positivity)
          have hsdiv0 : 0 ≤ s / (n : ℝ) ^ 2 :=
            div_nonneg hp.s_nonneg (sq_nonneg _)
          have hfront : 0 ≤
              (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) := by
            exact mul_nonneg hsdiv0
              (mul_nonneg (sq_nonneg M) (pow_nonneg (by norm_num) 3))
          have hboth := mul_le_mul hpoly hgeom (by positivity) (by positivity)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hboth hfront
        _ = (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
              (((r + 1 : ℕ) : ℝ) ^ 5 *
                (9 / 10 : ℝ) ^ (r - 3)) := by
          have hpolyPow : (((r + 1 : ℕ) : ℝ) ^ 3) *
                (((r + 1 : ℕ) : ℝ) ^ 2) =
              (((r + 1 : ℕ) : ℝ) ^ 5) := by
            rw [← pow_add]
          have hgeomPow : (9 / 10 : ℝ) ^ (g - 1) *
                (9 / 10 : ℝ) ^ (r - g - 2) =
              (9 / 10 : ℝ) ^ (r - 3) := by
            rw [← pow_add, hexp]
          rw [hpolyPow]
          calc
            (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
                ((((r + 1 : ℕ) : ℝ) ^ 5 *
                  (9 / 10 : ℝ) ^ (g - 1)) *
                  (9 / 10 : ℝ) ^ (r - g - 2)) =
              (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3) *
                (((r + 1 : ℕ) : ℝ) ^ 5 *
                  ((9 / 10 : ℝ) ^ (g - 1) *
                    (9 / 10 : ℝ) ^ (r - g - 2))) := by ac_rfl
            _ = _ := by rw [hgeomPow]

/-- The complete positive-incidence-excess sector through degree `R` is
uniformly `O(C(C₀) s / n²)`.  The displayed threshold is finite and is
exactly what turns each additional unit of excess into a factor at most
`1/2`; the `R^9 ≤ n` condition remains available in
`ValidTruncationParameters` for the surrounding truncation argument. -/
theorem positiveExcessTruncatedContribution_le {n R : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hp : ValidTruncationParameters n s R)
    (hE : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀)
    (ht : (n : ℝ) / 2 ≤ t)
    (hthreshold : 72 * max 1 C₀ * (R : ℝ) ^ 3 ≤ (n : ℝ)) :
    positiveExcessTruncatedContribution E t R ≤
      positiveExcessTruncationConstant C₀ * s / (n : ℝ) ^ 2 := by
  let M : ℝ := max 1 C₀
  let A : ℝ := (s / (n : ℝ) ^ 2) * (M ^ 2 * (36 : ℝ) ^ 3)
  let u : ℕ → ℝ := fun k ↦
    (((k + 4 : ℕ) : ℝ) ^ 6 * (9 / 10 : ℝ) ^ k)
  have hA0 : 0 ≤ A := by
    dsimp only [A, M]
    exact mul_nonneg
      (div_nonneg hp.s_nonneg (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) 3))
  have hu0 (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    positivity
  have husum : Summable u := by
    simpa only [u] using summable_positiveExcessTruncationMajorant
  have hinner (k : ℕ) (hk : k ∈ Finset.range (R - 2)) :
      (∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 3) g) ≤
        A * u k := by
    have hklt : k < R - 2 := Finset.mem_range.mp hk
    have hrR : k + 3 ≤ R := by
      have := hp.R_ge_three
      omega
    let B : ℝ := A *
      (((k + 4 : ℕ) : ℝ) ^ 5 * (9 / 10 : ℝ) ^ k)
    have hB0 : 0 ≤ B := by
      dsimp only [B]
      positivity
    have hfibre (g : ℕ) (hgmem : g ∈ Finset.Icc 1 (k + 1)) :
        connectedPartitionAbsoluteContribution E t (k + 3) g ≤ B := by
      have hg := (Finset.mem_Icc.mp hgmem).1
      have hgu := (Finset.mem_Icc.mp hgmem).2
      have hbound := positiveExcess_fixed_fibre_le hp hE hC₀ ht hthreshold
        (r := k + 3) (g := g) (by omega) hrR hg (by omega)
      dsimp only [B, A, M]
      simpa only [Nat.add_sub_cancel_left] using hbound
    calc
      (∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 3) g) ≤
          ∑ g ∈ Finset.Icc 1 (k + 1), B := by
        exact Finset.sum_le_sum fun g hg ↦ hfibre g hg
      _ = ((k + 1 : ℕ) : ℝ) * B := by
        simp
      _ ≤ A * u k := by
        have hkcast : (((k + 1 : ℕ) : ℝ)) ≤ (((k + 4 : ℕ) : ℝ)) := by
          exact_mod_cast (show k + 1 ≤ k + 4 by omega)
        have hpoly : (((k + 1 : ℕ) : ℝ)) *
              (((k + 4 : ℕ) : ℝ) ^ 5) ≤
            (((k + 4 : ℕ) : ℝ) ^ 6) := by
          calc
            (((k + 1 : ℕ) : ℝ)) * (((k + 4 : ℕ) : ℝ) ^ 5) ≤
                (((k + 4 : ℕ) : ℝ)) * (((k + 4 : ℕ) : ℝ) ^ 5) :=
              mul_le_mul_of_nonneg_right hkcast (by positivity)
            _ = (((k + 4 : ℕ) : ℝ) ^ 6) := by
              rw [show 6 = 5 + 1 by omega, pow_add, pow_one]
              ac_rfl
        have hmul := mul_le_mul_of_nonneg_right hpoly
          (pow_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) k)
        dsimp only [B, u]
        have hscaled := mul_le_mul_of_nonneg_left hmul hA0
        calc
          (((k + 1 : ℕ) : ℝ)) *
              (A * (((k + 4 : ℕ) : ℝ) ^ 5 * (9 / 10 : ℝ) ^ k)) =
            A * ((((k + 1 : ℕ) : ℝ)) *
              (((k + 4 : ℕ) : ℝ) ^ 5) * (9 / 10 : ℝ) ^ k) := by ac_rfl
          _ ≤ A * ((((k + 4 : ℕ) : ℝ) ^ 6) *
              (9 / 10 : ℝ) ^ k) := hscaled
  unfold positiveExcessTruncatedContribution
  calc
    (∑ k ∈ Finset.range (R - 2),
        ∑ g ∈ Finset.Icc 1 (k + 1),
          connectedPartitionAbsoluteContribution E t (k + 3) g) ≤
        ∑ k ∈ Finset.range (R - 2), A * u k := by
      exact Finset.sum_le_sum fun k hk ↦ hinner k hk
    _ = A * ∑ k ∈ Finset.range (R - 2), u k := by
      rw [Finset.mul_sum]
    _ ≤ A * ∑' k : ℕ, u k := by
      apply mul_le_mul_of_nonneg_left _ hA0
      exact Summable.sum_le_tsum (Finset.range (R - 2))
        (fun k hk ↦ hu0 k) husum
    _ = positiveExcessTruncationConstant C₀ * s / (n : ℝ) ^ 2 := by
      unfold positiveExcessTruncationConstant
      dsimp only [A, M, u]
      simp only [div_eq_mul_inv]
      ac_rfl


end LatinRectangles
