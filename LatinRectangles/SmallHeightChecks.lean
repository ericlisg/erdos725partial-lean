import LatinRectangles.Normalization
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact checks at heights zero, one, and two

This file formalizes the exact finite identities in the paper's
small-height consistency remark.  In particular, the second row of a
two-row Latin rectangle, expressed relative to the first, is a derangement.
-/

namespace LatinRectangles

open Equiv Fintype

/-- At height zero the exact count and the refined normalization are both
identically one. -/
theorem refinedNormalization_zero (n : ℕ) :
    refinedNormalization 0 n = 1 := by
  simp [refinedNormalization, fallingReal]

theorem rectangleCount_zero_eq_refinedNormalization (n : ℕ) :
    (rectangleCount 0 n : ℝ) = refinedNormalization 0 n := by
  rw [rectangleCount_zero, refinedNormalization_zero]
  norm_num

/-- At height one the refined normalization is exactly `n!`, for every
positive order.  Positivity is necessary because the displayed real formula
has a degenerate `0 / 0` specialization at `n = 0`. -/
theorem refinedNormalization_one {n : ℕ} (hn : 0 < n) :
    refinedNormalization 1 n = (n.factorial : ℝ) := by
  have hsub : n - 1 + 1 = n := by omega
  have hharm := harmonicReal_succ (n - 1)
  rw [hsub] at hharm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold refinedNormalization fallingReal
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_one,
    Nat.sub_zero, pow_one]
  rw [hharm]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    exact_mod_cast hsub
  rw [hcast]
  field_simp [hnR]
  ring_nf
  simp

theorem rectangleCount_one_eq_refinedNormalization {n : ℕ} (hn : 0 < n) :
    (rectangleCount 1 n : ℝ) = refinedNormalization 1 n := by
  rw [rectangleCount_one, refinedNormalization_one hn]

/-- For a fixed first row, admissible second rows are equivalent to
derangements: conjugate the new row by the inverse of the first row. -/
noncomputable def oneRowExtensionsEquivDerangements {n : ℕ}
    (R : LatinRectangle 1 n) : Extensions R ≃ derangements (Fin n) where
  toFun q :=
    ⟨q.1.trans (R.row 0).symm, by
      intro c hc
      have hc' := congrArg (R.row 0) hc
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hc'
      exact q.2 0 c hc'.symm⟩
  invFun d :=
    ⟨d.1.trans (R.row 0), by
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst i
      intro c hc
      have hc' := (R.row 0).injective hc
      exact d.2 c hc'.symm⟩
  left_inv q := by
    apply Subtype.ext
    apply Equiv.ext
    intro c
    simp
  right_inv d := by
    apply Subtype.ext
    apply Equiv.ext
    intro c
    simp

/-- Every one-row rectangle has exactly `numDerangements n` admissible
second rows. -/
theorem extensionCount_one_eq_numDerangements {n : ℕ}
    (R : LatinRectangle 1 n) :
    extensionCount R = numDerangements n := by
  rw [extensionCount]
  calc
    Fintype.card (Extensions R) = Fintype.card (derangements (Fin n)) :=
      Fintype.card_congr (oneRowExtensionsEquivDerangements R)
    _ = numDerangements n := card_derangements_fin_eq_numDerangements

/-- The exact height-two identity `L_{2,n} = n! D_n`. -/
theorem rectangleCount_two (n : ℕ) :
    rectangleCount 2 n = n.factorial * numDerangements n := by
  rw [show 2 = 1 + 1 by omega, rectangleCount_succ]
  simp_rw [extensionCount_one_eq_numDerangements]
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul]
  change rectangleCount 1 n * numDerangements n =
    n.factorial * numDerangements n
  rw [rectangleCount_one]

/-- The normalized derangement count is the `(n+1)`-term alternating
exponential sum. -/
theorem numDerangements_div_factorial_eq_alternating_sum (n : ℕ) :
    (numDerangements n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le hle]
  push_cast [Nat.factorial_dvd_factorial hle]
  field

/-- Explicit alternating-series remainder for the classical derangement
asymptotic.  This is the quantitative content of
`Dₙ=(n!/e)(1+O((n+1)!⁻¹))`. -/
theorem abs_numDerangements_div_factorial_sub_exp_neg_one_le (n : ℕ) :
    |(numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1)| ≤
      1 / ((n + 1).factorial : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ 1 / (k.factorial : ℝ)
  have hfanti : Antitone f := by
    intro a b hab
    dsimp only [f]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.factorial_le hab
  have hfs : Summable f := by
    simpa only [f, one_pow] using NormedSpace.expSeries_div_summable (1 : ℝ)
  have herr := alternating_series_error_bound f hfanti hfs (n + 1)
  have hsum : (∑' k : ℕ, (-1 : ℝ) ^ k * f k) = Real.exp (-1) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
    rw [Real.exp_eq_exp_ℝ]
    simpa only [f, div_eq_mul_inv, one_mul] using h
  rw [numDerangements_div_factorial_eq_alternating_sum]
  calc
    |∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) -
          Real.exp (-1)| =
        |Real.exp (-1) -
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ)| :=
      abs_sub_comm _ _
    _ = |(∑' k : ℕ, (-1 : ℝ) ^ k * f k) -
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * f k| := by
      rw [hsum]
      simp only [f, div_eq_mul_inv, one_mul]
    _ ≤ 1 / ((n + 1).factorial : ℝ) := by
      simpa only [f, div_eq_mul_inv] using herr

/-- Literal relative-error form of the derangement estimate in the paper. -/
theorem numDerangements_eq_factorial_mul_exp_neg_one_one_add_error (n : ℕ) :
    ∃ ε : ℝ,
      (numDerangements n : ℝ) =
          (n.factorial : ℝ) * Real.exp (-1) * (1 + ε) ∧
        |ε| ≤ Real.exp 1 / ((n + 1).factorial : ℝ) := by
  let d : ℝ := (numDerangements n : ℝ) / (n.factorial : ℝ)
  let ε : ℝ := Real.exp 1 * (d - Real.exp (-1))
  refine ⟨ε, ?_, ?_⟩
  · have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    dsimp only [ε, d]
    symm
    calc
      (n.factorial : ℝ) * Real.exp (-1) *
            (1 + Real.exp 1 *
              ((numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1))) =
          (n.factorial : ℝ) * Real.exp (-1) +
            (n.factorial : ℝ) * (Real.exp (-1) * Real.exp 1) *
              ((numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1)) := by
        ring
      _ = (numDerangements n : ℝ) := by
        rw [hexp]
        field_simp [hfac]
        ring
  · have hbase := abs_numDerangements_div_factorial_sub_exp_neg_one_le n
    dsimp only [ε, d]
    rw [abs_mul, abs_of_pos (Real.exp_pos 1)]
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hbase (Real.exp_pos 1).le

/-- The refined normalization at height two in the elementary form used for
the direct asymptotic check. -/
theorem refinedNormalization_two {n : ℕ} (hn : 2 < n) :
    refinedNormalization 2 n =
      ((n.factorial : ℕ) : ℝ) ^ 2 *
        (1 - (1 : ℝ) / n) ^ n *
          Real.exp ((1 : ℝ) / (2 * (n - 1 : ℕ))) := by
  rw [← oneRowFactor_product hn]
  simp [oneRowFactor, Finset.prod_range_succ]
  ring

/-- Exact finite quotient underlying the `k = 2` consistency expansion. -/
theorem rectangleCount_two_div_refinedNormalization {n : ℕ} (hn : 2 < n) :
    (rectangleCount 2 n : ℝ) / refinedNormalization 2 n =
      (((n.factorial : ℕ) : ℝ) * numDerangements n) /
        (((n.factorial : ℕ) : ℝ) ^ 2 *
          (1 - (1 : ℝ) / n) ^ n *
            Real.exp ((1 : ℝ) / (2 * (n - 1 : ℕ)))) := by
  rw [rectangleCount_two, refinedNormalization_two hn]
  norm_num

end LatinRectangles
