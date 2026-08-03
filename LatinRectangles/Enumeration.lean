import LatinRectangles.OneStep
import LatinRectangles.Normalization

/-!
# Telescoping the one-row estimate

This file isolates the final argument of the paper as a finite theorem.  Its
input is the uniform one-row relative error and its output is the claimed
quantitative logarithmic enumeration bound, with no asymptotic notation.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The exact ratio `L_{m+1,n}/L_{m,n}`. -/
noncomputable def extensionRatio (m n : ℕ) : ℝ :=
  (rectangleCount (m + 1) n : ℝ) / rectangleCount m n

theorem extensionRatio_pos {m n : ℕ} (hmn : m < n) :
    0 < extensionRatio m n := by
  rw [extensionRatio]
  have hnum : (0 : ℝ) < rectangleCount (m + 1) n := by
    exact_mod_cast rectangleCount_pos_of_le (Nat.succ_le_iff.mpr hmn)
  have hden : (0 : ℝ) < rectangleCount m n := by
    exact_mod_cast rectangleCount_pos_of_le hmn.le
  exact div_pos hnum hden

/-- The successive exact ratios telescope back to the rectangle count. -/
theorem extensionRatio_product {n k : ℕ} (hkn : k ≤ n) :
    ∏ m ∈ Finset.range k, extensionRatio m n = rectangleCount k n := by
  induction k with
  | zero => simp [rectangleCount_zero]
  | succ k ih =>
      have hk : k ≤ n := le_trans (Nat.le_succ k) hkn
      have hcount : (rectangleCount k n : ℝ) ≠ 0 := by
        exact_mod_cast (rectangleCount_pos_of_le hk).ne'
      rw [Finset.prod_range_succ, ih hk, extensionRatio]
      field_simp [hcount]

/-- Exact quotient form of the telescoping product. -/
theorem count_div_refined_eq_product_relative_step {n k : ℕ} (hkn : k < n) :
    (rectangleCount k n : ℝ) / refinedNormalization k n =
      ∏ m ∈ Finset.range k, extensionRatio m n / oneRowFactor m n := by
  rw [Finset.prod_div_distrib, extensionRatio_product hkn.le,
    oneRowFactor_product hkn]

/-- A local logarithm estimate used to pass from relative to logarithmic
errors. -/
theorem abs_log_le_two_abs_sub_one {x : ℝ} (hx : 0 < x)
    (hhalf : |x - 1| ≤ 1 / 2) :
    |Real.log x| ≤ 2 * |x - 1| := by
  have hxhalf : (1 / 2 : ℝ) ≤ x := by
    have := (abs_le.mp hhalf).1
    linarith
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hlog := Real.log_le_sub_one_of_pos hx
    linarith
  · have hxle : x ≤ 1 := le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx.le hxle),
      abs_of_nonpos (sub_nonpos.mpr hxle)]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hinv
    have hxne := hx.ne'
    have hratio : x⁻¹ - 1 ≤ 2 * (1 - x) := by
      rw [show x⁻¹ - 1 = (1 - x) / x by
        field_simp [hxne]]
      apply (div_le_iff₀ hx).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hxle) hx.le]
    linarith

theorem sum_range_cast_real (k : ℕ) :
    (∑ m ∈ Finset.range k, (m : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Fully finite form of the main telescoping implication.  A uniform
`C m/n²` one-step error gives a `C k²/n²` logarithmic error. -/
theorem quantitative_enumeration_of_one_step {n k : ℕ} (hkn : k < n)
    {C : ℝ} (hC : 0 ≤ C)
    (hsmall : C * (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2)
    (hstep : ∀ m ∈ Finset.range k,
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    |Real.log ((rectangleCount k n : ℝ) / refinedNormalization k n)| ≤
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) hkn
  have hfactor_pos : ∀ m ∈ Finset.range k,
      0 < extensionRatio m n / oneRowFactor m n := by
    intro m hm
    have hmn := lt_trans (Finset.mem_range.mp hm) hkn
    exact div_pos (extensionRatio_pos hmn) (oneRowFactor_pos hmn)
  have hfactor_half : ∀ m ∈ Finset.range k,
      |extensionRatio m n / oneRowFactor m n - 1| ≤ 1 / 2 := by
    intro m hm
    calc
      |extensionRatio m n / oneRowFactor m n - 1| ≤
          C * (m : ℝ) / (n : ℝ) ^ 2 := hstep m hm
      _ ≤ C * (k : ℝ) / (n : ℝ) ^ 2 := by
        gcongr
        exact_mod_cast (Finset.mem_range.mp hm).le
      _ ≤ 1 / 2 := hsmall
  rw [count_div_refined_eq_product_relative_step hkn,
    Real.log_prod (fun m hm ↦ (hfactor_pos m hm).ne')]
  calc
    |∑ m ∈ Finset.range k,
        Real.log (extensionRatio m n / oneRowFactor m n)| ≤
      ∑ m ∈ Finset.range k,
        |Real.log (extensionRatio m n / oneRowFactor m n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range k,
        2 * |extensionRatio m n / oneRowFactor m n - 1| := by
      apply Finset.sum_le_sum
      intro m hm
      exact abs_log_le_two_abs_sub_one (hfactor_pos m hm)
        (hfactor_half m hm)
    _ ≤ ∑ m ∈ Finset.range k,
        2 * (C * (m : ℝ) / (n : ℝ) ^ 2) := by
      gcongr with m hm
      exact hstep m hm
    _ = C * ((k : ℝ) * (k - 1)) / (n : ℝ) ^ 2 := by
      rw [show (∑ m ∈ Finset.range k,
          2 * (C * (m : ℝ) / (n : ℝ) ^ 2)) =
          (2 * C / (n : ℝ) ^ 2) * ∑ m ∈ Finset.range k, (m : ℝ) by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring]
      rw [sum_range_cast_real]
      ring
    _ ≤ C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hkminus : (k : ℝ) - 1 ≤ k := by linarith
      have hnum : C * ((k : ℝ) * (k - 1)) ≤ C * (k : ℝ) ^ 2 := by
        nlinarith
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)

/-- Adding the normalization comparison yields the coarser relative form. -/
theorem quantitative_enumeration_coarse_of_one_step {n k : ℕ} (hkn : k < n)
    {C : ℝ} (hC : 0 ≤ C)
    (hsmall : C * (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2)
    (hstep : ∀ m ∈ Finset.range k,
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        C * (m : ℝ) / (n : ℝ) ^ 2) :
    |Real.log ((rectangleCount k n : ℝ) / coarseNormalization k n)| ≤
      C * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        (k : ℝ) / (2 * (n - k : ℕ)) := by
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by
    exact_mod_cast (rectangleCount_pos_of_le hkn.le).ne'
  have href := (refinedNormalization_pos hkn).ne'
  have hcoarse := (coarseNormalization_pos hkn).ne'
  rw [show (rectangleCount k n : ℝ) / coarseNormalization k n =
      ((rectangleCount k n : ℝ) / refinedNormalization k n) *
        (refinedNormalization k n / coarseNormalization k n) by
    field_simp [hcount, href, hcoarse]]
  rw [Real.log_mul (div_ne_zero hcount href) (div_ne_zero href hcoarse)]
  exact (abs_add_le _ _).trans (add_le_add
    (quantitative_enumeration_of_one_step hkn hC hsmall hstep)
    (abs_log_refined_div_coarse_le hkn))

end LatinRectangles
