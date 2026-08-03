import LatinRectangles.Regression
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The determinant correction in one-row extension

This file formalizes the spectral estimates used in Section 6.  The line
norm argument is stated for an arbitrary finite real matrix and then applied
to the centred incidence Gram matrix.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The standard `sqrt(‖A‖₁‖A‖∞)` estimate, in squared finite-sum form. -/
theorem mulVec_sq_sum_le_of_line_l1 {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (rowBound columnBound : ℝ)
    (hrow0 : 0 ≤ rowBound) (_hcolumn0 : 0 ≤ columnBound)
    (hrow : ∀ i, ∑ j, |A i j| ≤ rowBound)
    (hcolumn : ∀ j, ∑ i, |A i j| ≤ columnBound)
    (x : κ → ℝ) :
    ∑ i, (A.mulVec x i) ^ 2 ≤
      rowBound * columnBound * ∑ j, x j ^ 2 := by
  have hone : ∀ i,
      (A.mulVec x i) ^ 2 ≤
        rowBound * ∑ j, |A i j| * x j ^ 2 := by
    intro i
    have hcs :
        (∑ j, A i j * x j) ^ 2 ≤
          (∑ j, |A i j|) * ∑ j, |A i j| * x j ^ 2 := by
      have hw := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
          (Finset.univ : Finset κ)
          (r := fun j ↦ A i j * x j)
          (f := fun j ↦ |A i j|)
          (g := fun j ↦ |A i j| * x j ^ 2)
          (fun _ _ ↦ abs_nonneg _)
          (fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (fun j _ ↦ by rw [mul_pow, ← sq_abs]; ring)
      simpa using hw
    rw [Matrix.mulVec, dotProduct]
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc
    (∑ i, (A.mulVec x i) ^ 2) ≤
        ∑ i, rowBound * ∑ j, |A i j| * x j ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hone i
    _ = rowBound * ∑ i, ∑ j, |A i j| * x j ^ 2 := by
      rw [Finset.mul_sum]
    _ = rowBound * ∑ j, ∑ i, |A i j| * x j ^ 2 := by
      rw [Finset.sum_comm]
    _ = rowBound * ∑ j, (∑ i, |A i j|) * x j ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ ≤ rowBound * ∑ j, columnBound * x j ^ 2 := by
      gcongr with j
      exact hcolumn j
    _ = rowBound * columnBound * ∑ j, x j ^ 2 := by
      rw [← Finset.mul_sum]
      ring

/-- The centred incidence matrix has Euclidean operator norm at most `2k`.
The paper sharpens the constant to `k`; the factor two is immaterial for all
orders of the determinant remainder and follows directly from the already
exact line norms. -/
theorem centeredMatrix_mulVec_sq_sum_le {k n : ℕ} (hkn : k ≤ n)
    (R : LatinRectangle k n) (x : Fin n → ℝ) :
    ∑ i, (centeredMatrix R).mulVec x i ^ 2 ≤
      (2 * (k : ℝ)) ^ 2 * ∑ j, x j ^ 2 := by
  rcases centeredMatrix_line_l1_le_two_mul hkn R with ⟨hrow, hcolumn⟩
  have h := mulVec_sq_sum_le_of_line_l1 (centeredMatrix R)
    (2 * (k : ℝ)) (2 * (k : ℝ)) (by positivity) (by positivity)
    hrow hcolumn x
  nlinarith

theorem usedMatrix_abs {k n : ℕ} (R : LatinRectangle k n) (i j : Fin n) :
    |usedMatrix R i j| = usedMatrix R i j := by
  classical
  by_cases h : Used R i j <;> simp [usedMatrix, indicator, h]

/-- The nonnegative `k`-regular incidence matrix has Euclidean operator
norm at most `k`. -/
theorem usedMatrix_mulVec_sq_sum_le {k n : ℕ}
    (R : LatinRectangle k n) (x : Fin n → ℝ) :
    ∑ i, (usedMatrix R).mulVec x i ^ 2 ≤
      (k : ℝ) ^ 2 * ∑ j, x j ^ 2 := by
  have hrow : ∀ i, ∑ j, |usedMatrix R i j| ≤ (k : ℝ) := by
    intro i
    simp_rw [usedMatrix_abs]
    exact (usedMatrix_row_sum R i).le
  have hcolumn : ∀ j, ∑ i, |usedMatrix R i j| ≤ (k : ℝ) := by
    intro j
    simp_rw [usedMatrix_abs]
    exact (usedMatrix_column_sum R j).le
  have h := mulVec_sq_sum_le_of_line_l1 (usedMatrix R)
    (k : ℝ) (k : ℝ) (by positivity) (by positivity) hrow hcolumn x
  nlinarith

noncomputable def centeredVector (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ x j - (∑ q, x q) / n

theorem centeredVector_sq_sum_le {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) :
    ∑ j, centeredVector n x j ^ 2 ≤ ∑ j, x j ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  simp only [centeredVector]
  calc
    (∑ j, (x j - (∑ q, x q) / n) ^ 2) =
        (∑ j, x j ^ 2) - (∑ q, x q) ^ 2 / n := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      simp
      field_simp [hnR.ne']
      ring
    _ ≤ ∑ j, x j ^ 2 := by
      have hnonneg : 0 ≤ (∑ q, x q) ^ 2 / (n : ℝ) :=
        div_nonneg (sq_nonneg _) hnR.le
      linarith

theorem centeredMatrix_mulVec_eq_used_centeredVector {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (x : Fin n → ℝ) :
    (centeredMatrix R).mulVec x =
      (usedMatrix R).mulVec (centeredVector n x) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext i
  simp only [Matrix.mulVec, dotProduct, centeredMatrix_apply, centeredVector]
  calc
    (∑ j, (usedMatrix R i j - (k : ℝ) / n) * x j) =
        (∑ j, usedMatrix R i j * x j) -
          ((k : ℝ) / n) * ∑ j, x j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ j, usedMatrix R i j *
        (x j - (∑ q, x q) / n) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [usedMatrix_row_sum]
      ring

/-- The sharp operator-norm estimate from Lemma 6.1. -/
theorem centeredMatrix_mulVec_sq_sum_le_sharp {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) (x : Fin n → ℝ) :
    ∑ i, (centeredMatrix R).mulVec x i ^ 2 ≤
      (k : ℝ) ^ 2 * ∑ j, x j ^ 2 := by
  rw [centeredMatrix_mulVec_eq_used_centeredVector hn]
  exact (usedMatrix_mulVec_sq_sum_le R (centeredVector n x)).trans
    (mul_le_mul_of_nonneg_left (centeredVector_sq_sum_le hn x) (sq_nonneg _))

/-- `Q=CᵀC/(n-k)²` is symmetric. -/
theorem normalizedGram_isHermitian {k n : ℕ} (R : LatinRectangle k n) :
    (normalizedGram R).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp only [normalizedGram, centeredGram,
    Matrix.transpose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A convenient factorization of `Q` as a Gram matrix. -/
theorem normalizedGram_eq_scaled_transpose_mul {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    normalizedGram R =
      (((1 : ℝ) / (n - k : ℕ)) • centeredMatrix R)ᵀ *
        (((1 : ℝ) / (n - k : ℕ)) • centeredMatrix R) := by
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
  ext i j
  simp only [normalizedGram, centeredGram, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [hd]

/-- Quadratic form identity for a real Gram matrix. -/
theorem transpose_mul_self_quadratic {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ∑ i, x i * ((Dᵀ * D).mulVec x i) =
      ∑ a, (D.mulVec x a) ^ 2 := by
  rw [← Matrix.mulVec_mulVec]
  change x ⬝ᵥ (Dᵀ.mulVec (D.mulVec x)) = _
  rw [Matrix.dotProduct_mulVec]
  have hvec : Matrix.vecMul x Dᵀ = D.mulVec x := by
    funext a
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hvec]
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Eigenvalues of the normalized Gram matrix are nonnegative. -/
theorem normalizedGram_eigenvalue_nonneg {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (i : Fin n) :
    0 ≤ (normalizedGram_isHermitian R).eigenvalues i := by
  let D : Matrix (Fin n) (Fin n) ℝ :=
    ((1 : ℝ) / (n - k : ℕ)) • centeredMatrix R
  have hQ : normalizedGram R = Dᵀ * D := by
    simpa only [D] using normalizedGram_eq_scaled_transpose_mul hkn R
  let hHerm := normalizedGram_isHermitian R
  let x : Fin n → ℝ := (hHerm.eigenvectorBasis i).ofLp
  let eig : ℝ := hHerm.eigenvalues i
  have hxne : x ≠ 0 := by
    exact (WithLp.ofLp_eq_zero 2).ne.mpr
      (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hxj⟩ := Function.ne_iff.mp hxne
  have hxsum : 0 < ∑ q, x q ^ 2 := by
    apply Finset.sum_pos'
    · intro q _
      positivity
    · exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hxj⟩
  have hquad := transpose_mul_self_quadratic D x
  have heig := hHerm.mulVec_eigenvectorBasis i
  have hleft : ∑ q, x q * (normalizedGram R).mulVec x q =
      eig * ∑ q, x q ^ 2 := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hnonneg : 0 ≤ eig * ∑ q, x q ^ 2 := by
    rw [← hleft, hQ, hquad]
    positivity
  simpa only [hHerm, eig] using (nonneg_of_mul_nonneg_left hnonneg hxsum)

/-- The sharp spectral-radius estimate needed for the determinant expansion. -/
theorem normalizedGram_eigenvalue_le {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (i : Fin n) :
    (normalizedGram_isHermitian R).eigenvalues i ≤
      (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 := by
  have hnNat : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hdpos : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := hdpos.ne'
  let D : Matrix (Fin n) (Fin n) ℝ :=
    ((1 : ℝ) / (n - k : ℕ)) • centeredMatrix R
  have hfactor : normalizedGram R = Dᵀ * D := by
    simpa only [D] using normalizedGram_eq_scaled_transpose_mul hkn R
  let hQ := normalizedGram_isHermitian R
  let x : Fin n → ℝ := (hQ.eigenvectorBasis i).ofLp
  let eig : ℝ := hQ.eigenvalues i
  have hxne : x ≠ 0 := by
    exact (WithLp.ofLp_eq_zero 2).ne.mpr
      (hQ.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hxj⟩ := Function.ne_iff.mp hxne
  have hxsum : 0 < ∑ q, x q ^ 2 := by
    apply Finset.sum_pos'
    · intro q _
      positivity
    · exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hxj⟩
  have heig := hQ.mulVec_eigenvectorBasis i
  have hleft : ∑ q, x q * (normalizedGram R).mulVec x q =
      eig * ∑ q, x q ^ 2 := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hquad : eig * ∑ q, x q ^ 2 = ∑ a, (D.mulVec x a) ^ 2 := by
    rw [← hleft, hfactor]
    exact transpose_mul_self_quadratic D x
  have hscale : ∑ a, (D.mulVec x a) ^ 2 =
      ((1 : ℝ) / (n - k : ℕ)) ^ 2 *
        ∑ a, (centeredMatrix R).mulVec x a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [D, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, dotProduct]
    have hsumfactor :
        (∑ b, (1 / ((n - k : ℕ) : ℝ)) *
          centeredMatrix R a b * x b) =
          (1 / ((n - k : ℕ) : ℝ)) *
            ∑ b, centeredMatrix R a b * x b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hsumfactor]
    ring
  have hop := centeredMatrix_mulVec_sq_sum_le_sharp hnNat R x
  have hbound : ∑ a, (D.mulVec x a) ^ 2 ≤
      ((k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2) *
        ∑ q, x q ^ 2 := by
    rw [hscale]
    calc
      ((1 : ℝ) / (n - k : ℕ)) ^ 2 *
          ∑ a, (centeredMatrix R).mulVec x a ^ 2 ≤
          ((1 : ℝ) / (n - k : ℕ)) ^ 2 *
            ((k : ℝ) ^ 2 * ∑ q, x q ^ 2) := by
        exact mul_le_mul_of_nonneg_left hop (sq_nonneg _)
      _ = _ := by
        field_simp [hd]
  have hprod : eig * ∑ q, x q ^ 2 ≤
      ((k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2) *
        ∑ q, x q ^ 2 := hquad.le.trans hbound
  nlinarith

/-- The absolute scalar logarithm remainder, obtained from the convergent
complex logarithm Taylor bound and specialized back to the positive real
axis. -/
theorem abs_neg_log_one_sub_remainder_le {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    |-Real.log (1 - q) - q| ≤ q ^ 2 / (2 * (1 - q)) := by
  have h := Complex.norm_log_one_sub_inv_sub_self_le
    (z := (q : ℂ)) (by simpa [abs_of_nonneg hq0] using hq1)
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  have hinvnonneg : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr hpos.le
  have hident :
      Complex.log (1 - (q : ℂ))⁻¹ - (q : ℂ) =
        ((-Real.log (1 - q) - q : ℝ) : ℂ) := by
    rw [show (1 - (q : ℂ)) = ((1 - q : ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_log hinvnonneg,
      Real.log_inv]
    push_cast
    ring
  rw [hident] at h
  have hright : q ^ 2 * (1 - q)⁻¹ / 2 =
      q ^ 2 / (2 * (1 - q)) := by
    field_simp [hpos.ne']
  have hnorm :
      ‖(((-Real.log (1 - q) - q : ℝ) : ℂ))‖ =
        |-Real.log (1 - q) - q| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hq0, hright] at h
  exact h

/-- Scalar second-order logarithm estimate used eigenvalue by eigenvalue. -/
theorem neg_log_one_sub_remainder_bounds {q ρ : ℝ}
    (hq0 : 0 ≤ q) (hqρ : q ≤ ρ) (hρ : ρ < 1) :
    0 ≤ -Real.log (1 - q) - q ∧
      -Real.log (1 - q) - q ≤ q ^ 2 / (2 * (1 - ρ)) := by
  have hq1 : q < 1 := lt_of_le_of_lt hqρ hρ
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  have hlower : 0 ≤ -Real.log (1 - q) - q := by
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlocal : |-Real.log (1 - q) - q| ≤ q ^ 2 / (2 * (1 - q)) := by
    exact abs_neg_log_one_sub_remainder_le hq0 hq1
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ
  have hcompare : q ^ 2 / (2 * (1 - q)) ≤
      q ^ 2 / (2 * (1 - ρ)) := by
    gcongr
  exact ⟨hlower, (le_abs_self _).trans (hlocal.trans hcompare)⟩

/-- The determinant potential `D=-log det(I-Q)/2`. -/
noncomputable def determinantPotential {k n : ℕ}
    (R : LatinRectangle k n) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Matrix.det (1 - normalizedGram R))

/-- The nonlinear part after subtracting the exact first trace. -/
noncomputable def determinantRemainder {k n : ℕ}
    (R : LatinRectangle k n) : ℝ :=
  determinantPotential R - (1 / 2 : ℝ) * Matrix.trace (normalizedGram R)

/-- Characteristic-polynomial evaluation gives the determinant as the
product of `1-q_i`. -/
theorem det_one_sub_normalizedGram_eq_prod_eigenvalues {k n : ℕ}
    (R : LatinRectangle k n) :
    Matrix.det (1 - normalizedGram R) =
      ∏ i, (1 - (normalizedGram_isHermitian R).eigenvalues i) := by
  let Q := normalizedGram R
  let hQ : Q.IsHermitian := normalizedGram_isHermitian R
  calc
    Matrix.det (1 - normalizedGram R) =
        (Matrix.charpoly Q).eval 1 := by
      simpa only [Q, Matrix.scalar_apply, ite_mul, one_mul,
        zero_mul] using (Matrix.eval_charpoly Q (1 : ℝ)).symm
    _ = ∏ i, (1 - hQ.eigenvalues i) := by
      rw [hQ.charpoly_eq, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp
    _ = _ := by rfl

/-- The trace of `Q²` is the sum of the squared Hermitian eigenvalues. -/
theorem trace_normalizedGram_sq_eq_sum_eigenvalues_sq {k n : ℕ}
    (R : LatinRectangle k n) :
    Matrix.trace (normalizedGram R * normalizedGram R) =
      ∑ i, (normalizedGram_isHermitian R).eigenvalues i ^ 2 := by
  let hQ : (normalizedGram R).IsHermitian := normalizedGram_isHermitian R
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hQ.eigenvectorUnitary
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (RCLike.ofReal ∘ hQ.eigenvalues)
  conv_lhs =>
    rw [hQ.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  change Matrix.trace (U * (A * (star U * (U * (A * star U))))) = _
  have hU : star U * U = 1 := by
    simpa only [U] using
      (Unitary.coe_star_mul_self hQ.eigenvectorUnitary)
  have hcollapse : star U * (U * (A * star U)) = A * star U := by
    rw [← Matrix.mul_assoc, hU, one_mul]
  rw [hcollapse]
  rw [← Matrix.mul_assoc A A (star U)]
  rw [← Matrix.mul_assoc U (A * A) (star U)]
  rw [Matrix.trace_mul_cycle U (A * A) (star U), hU, one_mul]
  simp only [A,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply]
  have hh : hQ = normalizedGram_isHermitian R := Subsingleton.elim _ _
  rw [hh]
  simp [pow_two]

/-- Exact eigenvalue representation of the nonlinear determinant
remainder. -/
theorem determinantRemainder_eq_eigenvalue_sum {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n)
    (hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1) :
    determinantRemainder R =
      (1 / 2 : ℝ) * ∑ i,
        (-Real.log (1 - (normalizedGram_isHermitian R).eigenvalues i) -
          (normalizedGram_isHermitian R).eigenvalues i) := by
  let hQ := normalizedGram_isHermitian R
  have hpos : ∀ i : Fin n, 0 < 1 - hQ.eigenvalues i := by
    intro i
    apply sub_pos.mpr
    exact lt_of_le_of_lt (normalizedGram_eigenvalue_le hkn R i) hsmall
  have hlog : Real.log (Matrix.det (1 - normalizedGram R)) =
      ∑ i, Real.log (1 - hQ.eigenvalues i) := by
    rw [det_one_sub_normalizedGram_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hpos i).ne'
  have htrace : Matrix.trace (normalizedGram R) =
      ∑ i, hQ.eigenvalues i := by
    simpa only [hQ] using hQ.trace_eq_sum_eigenvalues
  rw [determinantRemainder, determinantPotential, hlog, htrace]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Lemma 6.2's deterministic sign and trace-square bound. -/
theorem determinantRemainder_nonneg_and_le {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n)
    (hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1) :
    0 ≤ determinantRemainder R ∧
      determinantRemainder R ≤
        Matrix.trace (normalizedGram R * normalizedGram R) /
          (4 * (1 - (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2)) := by
  let ρ : ℝ := (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2
  let hQ := normalizedGram_isHermitian R
  have hterm : ∀ i : Fin n,
      0 ≤ -Real.log (1 - hQ.eigenvalues i) - hQ.eigenvalues i ∧
        -Real.log (1 - hQ.eigenvalues i) - hQ.eigenvalues i ≤
          (hQ.eigenvalues i) ^ 2 / (2 * (1 - ρ)) := by
    intro i
    exact neg_log_one_sub_remainder_bounds
      (normalizedGram_eigenvalue_nonneg hkn R i)
      (by simpa only [ρ, hQ] using normalizedGram_eigenvalue_le hkn R i)
      (by simpa only [ρ] using hsmall)
  have hrepr := determinantRemainder_eq_eigenvalue_sum hkn R hsmall
  constructor
  · rw [hrepr]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ (hterm i).1)
  · rw [hrepr, trace_normalizedGram_sq_eq_sum_eigenvalues_sq]
    have hden : 0 < 1 - ρ := sub_pos.mpr (by simpa only [ρ] using hsmall)
    calc
      (1 / 2 : ℝ) * ∑ i,
          (-Real.log (1 - hQ.eigenvalues i) - hQ.eigenvalues i) ≤
        (1 / 2 : ℝ) * ∑ i, (hQ.eigenvalues i) ^ 2 /
          (2 * (1 - ρ)) := by
            gcongr with i
            exact (hterm i).2
      _ = (∑ i, hQ.eigenvalues i ^ 2) / (4 * (1 - ρ)) := by
        rw [← Finset.sum_div]
        field_simp [hden.ne']
        ring
      _ = _ := by rfl

/-- Scaling `Q=CᵀC/(n-k)²` through the squared trace. -/
theorem trace_normalizedGram_sq {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    Matrix.trace (normalizedGram R * normalizedGram R) =
      Matrix.trace (centeredGram R * centeredGram R) /
        ((n - k : ℕ) : ℝ) ^ 4 := by
  have hd : ((n - k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
  let a : ℝ := 1 / ((n - k : ℕ) : ℝ) ^ 2
  have hmul : normalizedGram R * normalizedGram R =
      (a ^ 2) • (centeredGram R * centeredGram R) := by
    ext i j
    simp only [normalizedGram, a, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hmul, Matrix.trace_smul]
  simp only [smul_eq_mul, a]
  field_simp [hd]

/-- A pointwise form of the paper's `O(k³/n³)` determinant remainder,
with every constant displayed. -/
theorem determinantRemainder_pointwise_le {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n)
    (hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1) :
    determinantRemainder R ≤
      ((k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2) *
        ((k : ℝ) / (n - k : ℕ)) /
          (4 * (1 - (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2)) := by
  let ρ : ℝ := (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2
  let hQ := normalizedGram_isHermitian R
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by simpa only [ρ] using hsmall
  have hden : 0 < 4 * (1 - ρ) := by
    exact mul_pos (by norm_num) (sub_pos.mpr hρ1)
  have hsq : Matrix.trace (normalizedGram R * normalizedGram R) ≤
      ρ * Matrix.trace (normalizedGram R) := by
    rw [trace_normalizedGram_sq_eq_sum_eigenvalues_sq,
      hQ.trace_eq_sum_eigenvalues]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hq0 : 0 ≤ hQ.eigenvalues i := by
      simpa only [hQ] using normalizedGram_eigenvalue_nonneg hkn R i
    have hqρ : hQ.eigenvalues i ≤ ρ := by
      simpa only [ρ, hQ] using normalizedGram_eigenvalue_le hkn R i
    calc
      hQ.eigenvalues i ^ 2 = hQ.eigenvalues i * hQ.eigenvalues i := by
        ring
      _ ≤ ρ * hQ.eigenvalues i :=
        mul_le_mul_of_nonneg_right hqρ hq0
  calc
    determinantRemainder R ≤
        Matrix.trace (normalizedGram R * normalizedGram R) /
          (4 * (1 - ρ)) := by
      simpa only [ρ] using
        (determinantRemainder_nonneg_and_le hkn R hsmall).2
    _ ≤ ρ * Matrix.trace (normalizedGram R) / (4 * (1 - ρ)) := by
      exact div_le_div_of_nonneg_right hsq hden.le
    _ = _ := by
      rw [trace_normalizedGram hkn]

/-- Exact uniform-average consequence of the fourth-moment switching bound.
This is the quantitative content of `E U=O(k²/n³)`. -/
theorem average_determinantRemainder_le {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n)
    (hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      determinantRemainder R) ≤
      (((n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
        (((n - k : ℕ) : ℝ) ^ 4 *
          (4 * (1 - (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2))) := by
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (0 : ℝ) < rectangleCount k n := by exact_mod_cast hcountNat
  let den : ℝ := ((n - k : ℕ) : ℝ) ^ 4 *
    (4 * (1 - (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2))
  have hden : 0 < den := by
    dsimp only [den]
    have hdpos : (0 : ℝ) < (n - k : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hkn
    have hrho : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 :=
      hsmall
    exact mul_pos (pow_pos hdpos 4)
      (mul_pos (by norm_num) (sub_pos.mpr hrho))
  have hpoint : ∀ R : LatinRectangle k n,
      determinantRemainder R ≤
        Matrix.trace (centeredGram R * centeredGram R) / den := by
    intro R
    have hu := (determinantRemainder_nonneg_and_le hkn R hsmall).2
    rw [trace_normalizedGram_sq hkn R] at hu
    simpa only [den, div_div] using hu
  rw [rectangleAverage]
  calc
    (∑ R : LatinRectangle k n, determinantRemainder R) /
        (rectangleCount k n : ℝ) ≤
      (∑ R : LatinRectangle k n,
        Matrix.trace (centeredGram R * centeredGram R) / den) /
          (rectangleCount k n : ℝ) := by
      gcongr with R
      exact hpoint R
    _ = rectangleAverage (fun R : LatinRectangle k n ↦
        Matrix.trace (centeredGram R * centeredGram R)) / den := by
      rw [rectangleAverage, ← Finset.sum_div]
      ring
    _ ≤ (((n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) / den := by
      exact div_le_div_of_nonneg_right
        (average_trace_gram_sq_le hk hkn) hden.le
    _ = _ := by rfl

end LatinRectangles
