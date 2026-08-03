import LatinRectangles.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Used and centred incidence matrices

This file formalizes the matrices `M`, `Pi_0`, and `C` from Section 3 of the
paper and proves their exact line-sum identities.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The all-ones matrix `J`.  This is deliberately distinct from Lean's
matrix `1`, which denotes the identity matrix. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ ↦ 1

theorem rowAtColumn_injective {k n : ℕ} (R : LatinRectangle k n)
    (c : Fin n) : Function.Injective (fun i ↦ R.row i c) := by
  intro i j hij
  by_contra hne
  exact R.compatible i j hne c hij

theorem inverseAtSymbol_injective {k n : ℕ} (R : LatinRectangle k n)
    (s : Fin n) : Function.Injective (fun i ↦ (R.row i).symm s) := by
  intro i j hij
  by_contra hne
  have hcompat := R.compatible i j hne ((R.row i).symm s)
  apply hcompat
  calc
    R.row i ((R.row i).symm s) = s := Equiv.apply_symm_apply _ _
    _ = R.row j ((R.row j).symm s) := (Equiv.apply_symm_apply _ _).symm
    _ = R.row j ((R.row i).symm s) := congrArg (R.row j) hij.symm

/-- Exactly `k` symbols have been used in each column. -/
theorem used_symbol_sum {k n : ℕ} (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, indicator (Used R c s) = k := by
  classical
  have hfilter :
      Finset.univ.filter (Used R c) =
        Finset.univ.image (fun i ↦ R.row i c) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, by simpa using hi⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  calc
    (∑ s, indicator (Used R c s)) =
        (Finset.univ.filter (Used R c)).card := by
      simp [indicator]
    _ = (Finset.univ.image (fun i ↦ R.row i c)).card := by rw [hfilter]
    _ = Finset.univ.card :=
      Finset.card_image_of_injective _ (rowAtColumn_injective R c)
    _ = k := Fintype.card_fin k

/-- Exactly `k` columns contain each symbol. -/
theorem used_column_sum {k n : ℕ} (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, indicator (Used R c s) = k := by
  classical
  have hfilter :
      Finset.univ.filter (fun c ↦ Used R c s) =
        Finset.univ.image (fun i ↦ (R.row i).symm s) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, by apply Equiv.injective (R.row i); simpa using hi.symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, Equiv.apply_symm_apply _ _⟩
  calc
    (∑ c, indicator (Used R c s)) =
        (Finset.univ.filter (fun c ↦ Used R c s)).card := by
      simp [indicator]
    _ = (Finset.univ.image (fun i ↦ (R.row i).symm s)).card := by rw [hfilter]
    _ = Finset.univ.card :=
      Finset.card_image_of_injective _ (inverseAtSymbol_injective R s)
    _ = k := Fintype.card_fin k

/-- Exactly `n-k` symbols remain unused in each column. -/
theorem unused_symbol_sum {k n : ℕ} (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, indicator (¬ Used R c s) = n - k := by
  classical
  have hpartition :
      (∑ s, indicator (Used R c s)) +
          (∑ s, indicator (¬ Used R c s)) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ (s : Fin n),
          (indicator (Used R c s) + indicator (¬ Used R c s))) =
          ∑ _s : Fin n, 1 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : Used R c s <;> simp [indicator, hs]
      _ = n := by simp
  rw [used_symbol_sum] at hpartition
  omega

/-- Exactly `n-k` columns omit each symbol. -/
theorem unused_column_sum {k n : ℕ} (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, indicator (¬ Used R c s) = n - k := by
  classical
  have hpartition :
      (∑ c, indicator (Used R c s)) +
          (∑ c, indicator (¬ Used R c s)) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ (c : Fin n),
          (indicator (Used R c s) + indicator (¬ Used R c s))) =
          ∑ _c : Fin n, 1 := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : Used R c s <;> simp [indicator, hc]
      _ = n := by simp
  rw [used_column_sum] at hpartition
  omega

/-- The paper's used column--symbol incidence matrix `M`, over `ℝ`. -/
noncomputable def usedMatrix {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun c s ↦ (indicator (Used R c s) : ℝ)

theorem usedMatrix_row_sum {k n : ℕ} (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, usedMatrix R c s = (k : ℝ) := by
  simp only [usedMatrix, ← Nat.cast_sum]
  rw [used_symbol_sum]

theorem usedMatrix_column_sum {k n : ℕ} (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, usedMatrix R c s = (k : ℝ) := by
  simp only [usedMatrix, ← Nat.cast_sum]
  rw [used_column_sum]

/-- The rank-one projection `Pi_0 = (1/n) 11ᵀ`. -/
noncomputable def constantProjection (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun _ _ ↦ (n : ℝ)⁻¹

theorem constantProjection_row_sum {n : ℕ} (hn : 0 < n) (c : Fin n) :
    ∑ s, constantProjection n c s = 1 := by
  simp [constantProjection, hn.ne']

theorem constantProjection_column_sum {n : ℕ} (hn : 0 < n) (s : Fin n) :
    ∑ c, constantProjection n c s = 1 := by
  simp [constantProjection, hn.ne']

/-- The centred incidence matrix `C = M - k Pi_0`. -/
noncomputable def centeredMatrix {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℝ :=
  usedMatrix R - (k : ℝ) • constantProjection n

theorem centeredMatrix_row_sum {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, centeredMatrix R c s = 0 := by
  simp [centeredMatrix, usedMatrix_row_sum]
  rw [← Finset.mul_sum, constantProjection_row_sum hn]
  ring

theorem centeredMatrix_column_sum {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, centeredMatrix R c s = 0 := by
  simp [centeredMatrix, usedMatrix_column_sum]
  rw [← Finset.mul_sum, constantProjection_column_sum hn]
  ring

theorem usedMatrix_entry_sq {k n : ℕ} (R : LatinRectangle k n)
    (c s : Fin n) : (usedMatrix R c s) ^ 2 = usedMatrix R c s := by
  classical
  simp [usedMatrix, indicator]

theorem usedMatrix_total_sum {k n : ℕ} (R : LatinRectangle k n) :
    ∑ c, ∑ s, usedMatrix R c s = (n : ℝ) * k := by
  calc
    (∑ c, ∑ s, usedMatrix R c s) = ∑ _c : Fin n, (k : ℝ) := by
      apply Finset.sum_congr rfl
      intro c _
      exact usedMatrix_row_sum R c
    _ = (n : ℝ) * k := by simp

theorem centeredMatrix_apply {k n : ℕ} (R : LatinRectangle k n)
    (c s : Fin n) :
    centeredMatrix R c s = usedMatrix R c s - (k : ℝ) / n := by
  simp [centeredMatrix, constantProjection, div_eq_mul_inv]

theorem centeredMatrix_abs_apply {k n : ℕ} (hkn : k ≤ n)
    (R : LatinRectangle k n) (c s : Fin n) :
    |centeredMatrix R c s| =
      usedMatrix R c s * (1 - (k : ℝ) / n) +
        (1 - usedMatrix R c s) * ((k : ℝ) / n) := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) ≤ k := by positivity
  have hfrac0 : (0 : ℝ) ≤ (k : ℝ) / n := div_nonneg hkR hnR.le
  have hfrac1 : (k : ℝ) / n ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hkn)
  rw [centeredMatrix_apply]
  by_cases h : Used R c s
  · simp [usedMatrix, indicator, h, abs_of_nonneg (sub_nonneg.mpr hfrac1)]
  · simp [usedMatrix, indicator, h, abs_of_nonneg hfrac0]

/-- Exact absolute row line norm of the centred incidence matrix. -/
theorem centeredMatrix_row_l1 {k n : ℕ} (hkn : k ≤ n)
    (R : LatinRectangle k n) (c : Fin n) :
    ∑ s, |centeredMatrix R c s| =
      2 * (k : ℝ) * (n - k) / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt c.isLt
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcomp :
      (∑ s, (1 - usedMatrix R c s)) = (n : ℝ) - k := by
    rw [Finset.sum_sub_distrib, usedMatrix_row_sum]
    simp
  simp_rw [centeredMatrix_abs_apply hkn]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    usedMatrix_row_sum, hcomp]
  field_simp [hnR]
  ring

/-- Exact absolute column line norm of the centred incidence matrix. -/
theorem centeredMatrix_column_l1 {k n : ℕ} (hkn : k ≤ n)
    (R : LatinRectangle k n) (s : Fin n) :
    ∑ c, |centeredMatrix R c s| =
      2 * (k : ℝ) * (n - k) / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcomp :
      (∑ c, (1 - usedMatrix R c s)) = (n : ℝ) - k := by
    rw [Finset.sum_sub_distrib, usedMatrix_column_sum]
    simp
  simp_rw [centeredMatrix_abs_apply hkn]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    usedMatrix_column_sum, hcomp]
  field_simp [hnR]
  ring

theorem centeredMatrix_line_l1_le_two_mul {k n : ℕ} (hkn : k ≤ n)
    (R : LatinRectangle k n) :
    (∀ c, ∑ s, |centeredMatrix R c s| ≤ 2 * k) ∧
      (∀ s, ∑ c, |centeredMatrix R c s| ≤ 2 * k) := by
  constructor
  · intro c
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt c.isLt
    have hle : (n : ℝ) - k ≤ n := by
      have hkR : (0 : ℝ) ≤ k := by positivity
      linarith
    have hfrac : ((n : ℝ) - k) / n ≤ 1 :=
      (div_le_one hnR).2 hle
    rw [centeredMatrix_row_l1 hkn]
    calc
      2 * (k : ℝ) * ((n : ℝ) - k) / n =
          (2 * (k : ℝ)) * (((n : ℝ) - k) / n) := by ring
      _ ≤ (2 * (k : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring
  · intro s
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
    have hle : (n : ℝ) - k ≤ n := by
      have hkR : (0 : ℝ) ≤ k := by positivity
      linarith
    have hfrac : ((n : ℝ) - k) / n ≤ 1 :=
      (div_le_one hnR).2 hle
    rw [centeredMatrix_column_l1 hkn]
    calc
      2 * (k : ℝ) * ((n : ℝ) - k) / n =
          (2 * (k : ℝ)) * (((n : ℝ) - k) / n) := by ring
      _ ≤ (2 * (k : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by ring

/-- The exact Frobenius identity `‖C‖_F² = k(n-k)`. -/
theorem centeredMatrix_sq_sum {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) :
    ∑ c, ∑ s, (centeredMatrix R c s) ^ 2 = (k : ℝ) * (n - k) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [centeredMatrix_apply]
  calc
    (∑ c, ∑ s, (usedMatrix R c s - (k : ℝ) / n) ^ 2) =
        ∑ c, ∑ s, (usedMatrix R c s * (1 - 2 * ((k : ℝ) / n)) +
          ((k : ℝ) / n) ^ 2) := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro s _
      calc
        (usedMatrix R c s - (k : ℝ) / n) ^ 2 =
            (usedMatrix R c s) ^ 2 -
              2 * usedMatrix R c s * ((k : ℝ) / n) + ((k : ℝ) / n) ^ 2 := by ring
        _ = usedMatrix R c s -
              2 * usedMatrix R c s * ((k : ℝ) / n) + ((k : ℝ) / n) ^ 2 := by
          rw [usedMatrix_entry_sq]
        _ = usedMatrix R c s * (1 - 2 * ((k : ℝ) / n)) +
              ((k : ℝ) / n) ^ 2 := by ring
    _ = ((n : ℝ) * k) * (1 - 2 * ((k : ℝ) / n)) +
        ((n : ℝ) * n) * ((k : ℝ) / n) ^ 2 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [usedMatrix_total_sum]
      simp
      ring
    _ = (k : ℝ) * (n - k) := by
      field_simp
      ring

end LatinRectangles
