import LatinRectangles.OneStep
import LatinRectangles.Permanent

/-!
# Determinant potentials for small-line matrices

This file supplies the generic linear-algebra part of the permanent theorem.
For a real matrix `E` and a positive scale `t`, the paper uses

`D_E(t) = -1/2 log det (I - Eᵀ E / t²)`.

The results below are finite-dimensional and quantitative.  In particular,
they derive positivity and all eigenvalue bounds directly from the row and
column `ℓ¹` hypotheses in `SmallLineNormConditions`.
-/

open scoped BigOperators Matrix

namespace LatinRectangles

/-- The unscaled positive-semidefinite Gram matrix `EᵀE`. -/
noncomputable def permanentGram {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Eᵀ * E

/-- The Gram matrix at inverse scale `t⁻²`. -/
noncomputable def scaledPermanentGram {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / t ^ 2) • permanentGram E

/-- The determinant potential from Section 2.8 of the paper. -/
noncomputable def permanentDeterminantPotential {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Matrix.det (1 - scaledPermanentGram E t))

theorem permanentGram_isHermitian {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    (permanentGram E).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp only [permanentGram, Matrix.transpose_apply,
    star_trivial, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The fixed (unscaled) Gram eigenvalues used when differentiating in the
scale parameter. -/
noncomputable def permanentGramEigenvalue {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (permanentGram_isHermitian E).eigenvalues i

theorem permanentGramEigenvalue_nonneg {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ permanentGramEigenvalue E i := by
  simpa only [permanentGramEigenvalue, permanentGram] using
    Matrix.eigenvalues_conjTranspose_mul_self_nonneg E i

/-- A fixed-spectrum presentation of the determinant potential on its
positive domain.  This definition is convenient for one-variable calculus. -/
noncomputable def permanentEigenPotential {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i,
    -Real.log (1 - permanentGramEigenvalue E i / t ^ 2)

/-- The explicit first derivative of `permanentEigenPotential`. -/
noncomputable def permanentEigenPotentialDeriv {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  -∑ i, permanentGramEigenvalue E i /
    (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2))

/-- The explicit second derivative, in the algebraically economical form
`λ(3t²-λ)/(t³-λt)²`. -/
noncomputable def permanentEigenPotentialSecondDeriv {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑ i, permanentGramEigenvalue E i *
    (3 * t ^ 2 - permanentGramEigenvalue E i) /
      (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2

theorem scaledPermanentGram_isHermitian {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (scaledPermanentGram E t).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp only [scaledPermanentGram, permanentGram,
    Matrix.transpose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem scaledPermanentGram_eq_scaled_transpose_mul {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : t ≠ 0) :
    scaledPermanentGram E t =
      (((1 : ℝ) / t) • E)ᵀ * (((1 : ℝ) / t) • E) := by
  ext i j
  simp only [scaledPermanentGram, permanentGram, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [ht]

/-- Every eigenvalue of `EᵀE/t²` is nonnegative. -/
theorem scaledPermanentGram_eigenvalue_nonneg {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : t ≠ 0)
    (i : Fin n) :
    0 ≤ (scaledPermanentGram_isHermitian E t).eigenvalues i := by
  let D : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / t) • E
  have hQ : scaledPermanentGram E t = Dᵀ * D := by
    simpa only [D] using scaledPermanentGram_eq_scaled_transpose_mul E ht
  let hHerm := scaledPermanentGram_isHermitian E t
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
  have hleft : ∑ q, x q * (scaledPermanentGram E t).mulVec x q =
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
  simpa only [hHerm, eig] using
    (nonneg_of_mul_nonneg_left hnonneg hxsum)

/-- The `ℓ¹` line bounds imply the sharp squared operator estimate
`‖E x‖² ≤ s² ‖x‖²`. -/
theorem smallLine_mulVec_sq_sum_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (x : Fin n → ℝ) :
    ∑ i, E.mulVec x i ^ 2 ≤ s ^ 2 * ∑ j, x j ^ 2 := by
  have hline := mulVec_sq_sum_le_of_line_l1 E s s hs hs
    h.row_l1_le h.column_l1_le x
  nlinarith

/-- The unscaled Gram eigenvalues are bounded by `s²`. -/
theorem permanentGramEigenvalue_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (i : Fin n) :
    permanentGramEigenvalue E i ≤ s ^ 2 := by
  let hG := permanentGram_isHermitian E
  let x : Fin n → ℝ := (hG.eigenvectorBasis i).ofLp
  let eig : ℝ := hG.eigenvalues i
  have hxne : x ≠ 0 := by
    exact (WithLp.ofLp_eq_zero 2).ne.mpr
      (hG.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hxj⟩ := Function.ne_iff.mp hxne
  have hxsum : 0 < ∑ q, x q ^ 2 := by
    apply Finset.sum_pos'
    · intro q _
      positivity
    · exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hxj⟩
  have heig := hG.mulVec_eigenvectorBasis i
  have hleft : ∑ q, x q * (permanentGram E).mulVec x q =
      eig * ∑ q, x q ^ 2 := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hquad : eig * ∑ q, x q ^ 2 = ∑ a, E.mulVec x a ^ 2 := by
    rw [← hleft, permanentGram]
    exact transpose_mul_self_quadratic E x
  have hop := smallLine_mulVec_sq_sum_le h hs x
  have hprod : eig * ∑ q, x q ^ 2 ≤
      s ^ 2 * ∑ q, x q ^ 2 := hquad.le.trans hop
  have heigle : eig ≤ s ^ 2 := by nlinarith
  simpa only [permanentGramEigenvalue, hG, eig] using heigle

/-- Every eigenvalue of `EᵀE/t²` is at most `(s/t)²`. -/
theorem scaledPermanentGram_eigenvalue_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (i : Fin n) :
    (scaledPermanentGram_isHermitian E t).eigenvalues i ≤
      s ^ 2 / t ^ 2 := by
  have htne : t ≠ 0 := ht.ne'
  let D : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / t) • E
  have hfactor : scaledPermanentGram E t = Dᵀ * D := by
    simpa only [D] using scaledPermanentGram_eq_scaled_transpose_mul E htne
  let hQ := scaledPermanentGram_isHermitian E t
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
  have hleft : ∑ q, x q * (scaledPermanentGram E t).mulVec x q =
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
      ((1 : ℝ) / t) ^ 2 * ∑ a, E.mulVec x a ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [D, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, dotProduct]
    have hsumfactor :
        (∑ b, (1 / t) * E a b * x b) = (1 / t) * ∑ b, E a b * x b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hsumfactor]
    ring
  have hop := smallLine_mulVec_sq_sum_le h hs x
  have hbound : ∑ a, (D.mulVec x a) ^ 2 ≤
      (s ^ 2 / t ^ 2) * ∑ q, x q ^ 2 := by
    rw [hscale]
    calc
      ((1 : ℝ) / t) ^ 2 * ∑ a, E.mulVec x a ^ 2 ≤
          ((1 : ℝ) / t) ^ 2 * (s ^ 2 * ∑ q, x q ^ 2) := by
        exact mul_le_mul_of_nonneg_left hop (sq_nonneg _)
      _ = _ := by field_simp [htne]
  have hprod : eig * ∑ q, x q ^ 2 ≤
      (s ^ 2 / t ^ 2) * ∑ q, x q ^ 2 := hquad.le.trans hbound
  nlinarith

/-- The trace of the scaled Gram matrix is the scaled Frobenius square. -/
theorem trace_scaledPermanentGram {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix.trace (scaledPermanentGram E t) =
      (∑ i, ∑ j, E i j ^ 2) / t ^ 2 := by
  rw [scaledPermanentGram, Matrix.trace_smul]
  simp only [smul_eq_mul, permanentGram, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum_permanentGramEigenvalue_eq_frobenius_sq {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, permanentGramEigenvalue E i = ∑ i, ∑ j, E i j ^ 2 := by
  let hG := permanentGram_isHermitian E
  calc
    (∑ i, permanentGramEigenvalue E i) = Matrix.trace (permanentGram E) := by
      simpa only [permanentGramEigenvalue, hG] using
        hG.trace_eq_sum_eigenvalues.symm
    _ = Matrix.trace (scaledPermanentGram E 1) := by
      congr 1
      ext i j
      simp [scaledPermanentGram]
    _ = ∑ i, ∑ j, E i j ^ 2 := by
      simpa using trace_scaledPermanentGram E 1

/-- Bounded entries and a row-line bound control the Frobenius square by
`C₀ n s`. -/
theorem frobenius_sq_le_entry_mul_line {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hC₀ : 0 ≤ C₀) :
    ∑ i, ∑ j, E i j ^ 2 ≤ C₀ * (n : ℝ) * s := by
  have hone : ∀ i j, E i j ^ 2 ≤ C₀ * |E i j| := by
    intro i j
    calc
      E i j ^ 2 = |E i j| * |E i j| := by rw [← sq_abs]; ring
      _ ≤ C₀ * |E i j| :=
        mul_le_mul_of_nonneg_right (h.entry_abs_le i j) (abs_nonneg _)
  calc
    (∑ i, ∑ j, E i j ^ 2) ≤
        ∑ i, ∑ j, C₀ * |E i j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hone i j
    _ = ∑ i, C₀ * ∑ j, |E i j| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ ∑ _i : Fin n, C₀ * s := by
      gcongr with i
      exact h.row_l1_le i
    _ = C₀ * (n : ℝ) * s := by simp; ring

/-- Characteristic-polynomial evaluation gives the determinant as the
product of the factors `1-qᵢ`. -/
theorem det_one_sub_scaledPermanentGram_eq_prod_eigenvalues {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix.det (1 - scaledPermanentGram E t) =
      ∏ i, (1 - (scaledPermanentGram_isHermitian E t).eigenvalues i) := by
  let Q := scaledPermanentGram E t
  let hQ : Q.IsHermitian := scaledPermanentGram_isHermitian E t
  calc
    Matrix.det (1 - scaledPermanentGram E t) =
        (Matrix.charpoly Q).eval 1 := by
      simpa only [Q, Matrix.scalar_apply, ite_mul, one_mul, zero_mul] using
        (Matrix.eval_charpoly Q (1 : ℝ)).symm
    _ = ∏ i, (1 - hQ.eigenvalues i) := by
      rw [hQ.charpoly_eq, Polynomial.eval_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp
    _ = _ := by rfl

/-- The same determinant product written with the fixed eigenvalues of
`EᵀE`.  This form is essential for differentiating with respect to `t`. -/
theorem det_one_sub_scaledPermanentGram_eq_prod_gramEigenvalues {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix.det (1 - scaledPermanentGram E t) =
      ∏ i, (1 - permanentGramEigenvalue E i / t ^ 2) := by
  let G : Matrix (Fin n) (Fin n) ℝ := permanentGram E
  let hG : G.IsHermitian := permanentGram_isHermitian E
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hG.eigenvectorUnitary
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  let B : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / t ^ 2) • A
  have hUstar : U * star U = 1 := by
    simpa only [U] using
      (Unitary.coe_mul_star_self hG.eigenvectorUnitary)
  have hstarU : star U * U = 1 := by
    simpa only [U] using
      (Unitary.coe_star_mul_self hG.eigenvectorUnitary)
  have hconj : 1 - scaledPermanentGram E t = U * B * star U := by
    have hspectral : G = U * A * star U := by
      simpa only [G, U, A] using hG.spectral_theorem
    rw [scaledPermanentGram, show permanentGram E = G by rfl, hspectral]
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hUstar]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  have hdetunit : Matrix.det U * Matrix.det (star U) = 1 := by
    rw [← Matrix.det_mul, hUstar, Matrix.det_one]
  have hdetconj : Matrix.det U * Matrix.det B * Matrix.det (star U) =
      Matrix.det B := by
    calc
      Matrix.det U * Matrix.det B * Matrix.det (star U) =
          Matrix.det B * (Matrix.det U * Matrix.det (star U)) := by ring
      _ = Matrix.det B := by rw [hdetunit, mul_one]
  rw [hdetconj]
  have hBdiag : B = Matrix.diagonal
      (fun i ↦ 1 - hG.eigenvalues i / t ^ 2) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [B, A]
      ring
    · simp [B, A, hij]
  rw [hBdiag, Matrix.det_diagonal]
  simp only [permanentGramEigenvalue]

/-- Fixed-spectrum representation of the determinant potential. -/
theorem permanentDeterminantPotential_eq_gramEigenvalue_sum {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    permanentDeterminantPotential E t = permanentEigenPotential E t := by
  have hpos : ∀ i : Fin n,
      0 < 1 - permanentGramEigenvalue E i / t ^ 2 := by
    intro i
    apply sub_pos.mpr
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    calc
      permanentGramEigenvalue E i / t ^ 2 ≤ s ^ 2 / t ^ 2 :=
        div_le_div_of_nonneg_right (permanentGramEigenvalue_le h hs i) ht2.le
      _ < 1 := hsmall
  have hlog : Real.log (Matrix.det (1 - scaledPermanentGram E t)) =
      ∑ i, Real.log (1 - permanentGramEigenvalue E i / t ^ 2) := by
    rw [det_one_sub_scaledPermanentGram_eq_prod_gramEigenvalues]
    exact Real.log_prod fun i _ ↦ (hpos i).ne'
  rw [permanentDeterminantPotential, permanentEigenPotential, hlog,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hasDerivAt_permanentEigenPotential_term (lam t : ℝ)
    (ht : t ≠ 0) (hgap : 1 - lam / t ^ 2 ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * -Real.log (1 - lam / x ^ 2))
      (-lam / (t ^ 3 * (1 - lam / t ^ 2))) t := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    all_goals simp
  have hquot : HasDerivAt (fun x : ℝ ↦ lam / x ^ 2)
      ((0 * t ^ 2 - lam * (2 * t)) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_const t lam).div hpow (pow_ne_zero 2 ht)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - lam / x ^ 2)
      (0 - ((0 * t ^ 2 - lam * (2 * t)) / (t ^ 2) ^ 2)) t :=
    (hasDerivAt_const t 1).sub hquot
  have hlog := hinner.log hgap
  have hneg := hlog.neg
  have hscaled := hneg.const_mul (1 / 2 : ℝ)
  convert hscaled using 1
  all_goals
    field_simp [ht, hgap]
    ring

theorem hasDerivAt_permanentEigenPotential {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (ht : t ≠ 0)
    (hgap : ∀ i : Fin n,
      1 - permanentGramEigenvalue E i / t ^ 2 ≠ 0) :
    HasDerivAt (permanentEigenPotential E)
      (permanentEigenPotentialDeriv E t) t := by
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) *
        -Real.log (1 - permanentGramEigenvalue E i / x ^ 2))
      (-permanentGramEigenvalue E i /
        (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2))) t := by
    intro i
    exact hasDerivAt_permanentEigenPotential_term _ _ ht (hgap i)
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ i, (1 / 2 : ℝ) *
        -Real.log (1 - permanentGramEigenvalue E i / x ^ 2))
      (∑ i, -permanentGramEigenvalue E i /
        (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2))) t := by
    have hraw := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
    convert hraw using 1
    funext x
    simp
  convert hsum using 1
  · funext x
    rw [permanentEigenPotential, Finset.mul_sum]
  · rw [permanentEigenPotentialDeriv]
    calc
      -∑ i, permanentGramEigenvalue E i /
          (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2)) =
          ∑ i, -(permanentGramEigenvalue E i /
            (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2))) := by
        rw [Finset.sum_neg_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem hasDerivAt_permanentEigenPotentialDeriv_term (lam t : ℝ)
    (ht : t ≠ 0) (hgap : 1 - lam / t ^ 2 ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ -lam / (x ^ 3 * (1 - lam / x ^ 2)))
      (lam * (3 * t ^ 2 - lam) / (t ^ 3 - lam * t) ^ 2) t := by
  have hpow2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    all_goals simp
  have hquot : HasDerivAt (fun x : ℝ ↦ lam / x ^ 2)
      ((0 * t ^ 2 - lam * (2 * t)) / (t ^ 2) ^ 2) t :=
    (hasDerivAt_const t lam).div hpow2 (pow_ne_zero 2 ht)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - lam / x ^ 2)
      (0 - ((0 * t ^ 2 - lam * (2 * t)) / (t ^ 2) ^ 2)) t :=
    (hasDerivAt_const t 1).sub hquot
  have hpow3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
    convert (hasDerivAt_id t).pow 3 using 1
    all_goals simp
  have hden := hpow3.mul hinner
  have hdne : t ^ 3 * (1 - lam / t ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ht) hgap
  have hres := (hasDerivAt_const t (-lam)).div hden hdne
  simp only [Pi.mul_apply] at hres
  convert hres using 1
  field_simp [ht, hgap]
  ring

theorem hasDerivAt_permanentEigenPotentialDeriv {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (ht : t ≠ 0)
    (hgap : ∀ i : Fin n,
      1 - permanentGramEigenvalue E i / t ^ 2 ≠ 0) :
    HasDerivAt (permanentEigenPotentialDeriv E)
      (permanentEigenPotentialSecondDeriv E t) t := by
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun x : ℝ ↦ -permanentGramEigenvalue E i /
        (x ^ 3 * (1 - permanentGramEigenvalue E i / x ^ 2)))
      (permanentGramEigenvalue E i *
        (3 * t ^ 2 - permanentGramEigenvalue E i) /
          (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2) t := by
    intro i
    exact hasDerivAt_permanentEigenPotentialDeriv_term _ _ ht (hgap i)
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ i, -permanentGramEigenvalue E i /
        (x ^ 3 * (1 - permanentGramEigenvalue E i / x ^ 2)))
      (∑ i, permanentGramEigenvalue E i *
        (3 * t ^ 2 - permanentGramEigenvalue E i) /
          (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2) t := by
    have hraw := HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
    convert hraw using 1
    funext x
    simp
  convert hsum using 1
  · funext x
    rw [permanentEigenPotentialDeriv]
    calc
      -∑ i, permanentGramEigenvalue E i /
          (x ^ 3 * (1 - permanentGramEigenvalue E i / x ^ 2)) =
          ∑ i, -(permanentGramEigenvalue E i /
            (x ^ 3 * (1 - permanentGramEigenvalue E i / x ^ 2))) := by
        rw [Finset.sum_neg_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- Explicit first-derivative bound from Lemma 2.14.  The convenient
hypothesis `2s ≤ t` is stronger than the eventual hypothesis used in the
paper and yields a uniform denominator of `1/2`. -/
theorem abs_permanentEigenPotentialDeriv_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hC₀ : 0 ≤ C₀) (ht : 0 < t) (hst : 2 * s ≤ t) :
    |permanentEigenPotentialDeriv E t| ≤
      2 * C₀ * (n : ℝ) * s / t ^ 3 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hsquare : s ^ 2 / t ^ 2 ≤ 1 / 4 := by
    have hsle : s ≤ t / 2 := by linarith
    have hs2 : s ^ 2 ≤ (t / 2) ^ 2 := by nlinarith
    apply (div_le_iff₀ ht2).2
    nlinarith
  have hterm0 : ∀ i : Fin n,
      0 ≤ permanentGramEigenvalue E i /
        (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2)) := by
    intro i
    have hq := permanentGramEigenvalue_nonneg E i
    have hqle := (div_le_div_of_nonneg_right
      (permanentGramEigenvalue_le h hs i) ht2.le).trans hsquare
    have hgap : 0 < 1 - permanentGramEigenvalue E i / t ^ 2 := by
      linarith
    exact div_nonneg hq (mul_nonneg (pow_nonneg ht.le 3) hgap.le)
  have htermle : ∀ i : Fin n,
      permanentGramEigenvalue E i /
          (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2)) ≤
        2 * permanentGramEigenvalue E i / t ^ 3 := by
    intro i
    have hq := permanentGramEigenvalue_nonneg E i
    have hqle := (div_le_div_of_nonneg_right
      (permanentGramEigenvalue_le h hs i) ht2.le).trans hsquare
    have hgap : (1 / 2 : ℝ) ≤
        1 - permanentGramEigenvalue E i / t ^ 2 := by linarith
    have ht3 : 0 < t ^ 3 := pow_pos ht 3
    calc
      permanentGramEigenvalue E i /
          (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2)) ≤
          permanentGramEigenvalue E i / (t ^ 3 * (1 / 2 : ℝ)) := by
        gcongr
      _ = 2 * permanentGramEigenvalue E i / t ^ 3 := by
        field_simp [ht.ne']
  rw [permanentEigenPotentialDeriv, abs_neg,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm0 i)]
  calc
    (∑ i, permanentGramEigenvalue E i /
        (t ^ 3 * (1 - permanentGramEigenvalue E i / t ^ 2))) ≤
        ∑ i, 2 * permanentGramEigenvalue E i / t ^ 3 := by
      apply Finset.sum_le_sum
      intro i _
      exact htermle i
    _ = 2 * (∑ i, permanentGramEigenvalue E i) / t ^ 3 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = 2 * (∑ i, ∑ j, E i j ^ 2) / t ^ 3 := by
      rw [sum_permanentGramEigenvalue_eq_frobenius_sq]
    _ ≤ 2 * (C₀ * (n : ℝ) * s) / t ^ 3 := by
      have hfac : 0 ≤ 2 / t ^ 3 := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left
          (frobenius_sq_le_entry_mul_line h hC₀) hfac
    _ = _ := by ring

/-- Explicit second-derivative bound from Lemma 2.14. -/
theorem abs_permanentEigenPotentialSecondDeriv_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hC₀ : 0 ≤ C₀) (ht : 0 < t) (hst : 2 * s ≤ t) :
    |permanentEigenPotentialSecondDeriv E t| ≤
      12 * C₀ * (n : ℝ) * s / t ^ 4 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hsquare : s ^ 2 ≤ t ^ 2 / 4 := by
    have hsle : s ≤ t / 2 := by linarith
    nlinarith
  have hterm0 : ∀ i : Fin n, 0 ≤
      permanentGramEigenvalue E i *
        (3 * t ^ 2 - permanentGramEigenvalue E i) /
          (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2 := by
    intro i
    have hlam0 := permanentGramEigenvalue_nonneg E i
    have hlamle := (permanentGramEigenvalue_le h hs i).trans hsquare
    have hnum : 0 ≤ permanentGramEigenvalue E i *
        (3 * t ^ 2 - permanentGramEigenvalue E i) := by
      apply mul_nonneg hlam0
      nlinarith
    exact div_nonneg hnum (sq_nonneg _)
  have htermle : ∀ i : Fin n,
      permanentGramEigenvalue E i *
          (3 * t ^ 2 - permanentGramEigenvalue E i) /
            (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2 ≤
        12 * permanentGramEigenvalue E i / t ^ 4 := by
    intro i
    let lam : ℝ := permanentGramEigenvalue E i
    have hlam0 : 0 ≤ lam := permanentGramEigenvalue_nonneg E i
    have hlamle : lam ≤ t ^ 2 / 4 :=
      (permanentGramEigenvalue_le h hs i).trans hsquare
    have hbase : t ^ 3 / 2 ≤ t ^ 3 - lam * t := by
      have : t * (t ^ 2 / 2) ≤ t * (t ^ 2 - lam) := by
        apply mul_le_mul_of_nonneg_left (by nlinarith) ht.le
      nlinarith
    have hbase0 : 0 ≤ t ^ 3 / 2 := by positivity
    have hden0 : 0 ≤ t ^ 3 - lam * t := hbase0.trans hbase
    have hnum : lam * (3 * t ^ 2 - lam) ≤
        3 * lam * t ^ 2 := by nlinarith
    calc
      lam * (3 * t ^ 2 - lam) / (t ^ 3 - lam * t) ^ 2 ≤
          (3 * lam * t ^ 2) / (t ^ 3 / 2) ^ 2 := by
        gcongr
      _ = 12 * lam / t ^ 4 := by
        field_simp [ht.ne']
        ring
  rw [permanentEigenPotentialSecondDeriv,
    abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hterm0 i)]
  calc
    (∑ i, permanentGramEigenvalue E i *
        (3 * t ^ 2 - permanentGramEigenvalue E i) /
          (t ^ 3 - permanentGramEigenvalue E i * t) ^ 2) ≤
        ∑ i, 12 * permanentGramEigenvalue E i / t ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      exact htermle i
    _ = 12 * (∑ i, permanentGramEigenvalue E i) / t ^ 4 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = 12 * (∑ i, ∑ j, E i j ^ 2) / t ^ 4 := by
      rw [sum_permanentGramEigenvalue_eq_frobenius_sq]
    _ ≤ 12 * (C₀ * (n : ℝ) * s) / t ^ 4 := by
      have hfac : 0 ≤ 12 / t ^ 4 := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left
          (frobenius_sq_le_entry_mul_line h hC₀) hfac
    _ = _ := by ring

/-- Eigenvalue representation of the determinant potential. -/
theorem permanentDeterminantPotential_eq_eigenvalue_sum {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    permanentDeterminantPotential E t =
      (1 / 2 : ℝ) * ∑ i,
        -Real.log (1 - (scaledPermanentGram_isHermitian E t).eigenvalues i) := by
  let hQ := scaledPermanentGram_isHermitian E t
  have hpos : ∀ i : Fin n, 0 < 1 - hQ.eigenvalues i := by
    intro i
    apply sub_pos.mpr
    exact lt_of_le_of_lt (scaledPermanentGram_eigenvalue_le h hs ht i) hsmall
  have hlog : Real.log (Matrix.det (1 - scaledPermanentGram E t)) =
      ∑ i, Real.log (1 - hQ.eigenvalues i) := by
    rw [det_one_sub_scaledPermanentGram_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hpos i).ne'
  rw [permanentDeterminantPotential, hlog, Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Under the small-line spectral-radius hypothesis, the determinant in the
paper's logarithmic permanent approximation is strictly positive. -/
theorem det_one_sub_scaledPermanentGram_pos {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    0 < Matrix.det (1 - scaledPermanentGram E t) := by
  rw [det_one_sub_scaledPermanentGram_eq_prod_eigenvalues]
  apply Finset.prod_pos
  intro i hi
  exact sub_pos.mpr
    (lt_of_le_of_lt (scaledPermanentGram_eigenvalue_le h hs ht i) hsmall)

/-- A completely explicit form of the first bound in Lemma 2.14. -/
theorem permanentDeterminantPotential_nonneg_and_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t ρ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (hC₀ : 0 ≤ C₀) (ht : 0 < t)
    (hρ : s ^ 2 / t ^ 2 ≤ ρ) (hρone : ρ < 1) :
    0 ≤ permanentDeterminantPotential E t ∧
      permanentDeterminantPotential E t ≤
        C₀ * (n : ℝ) * s / (2 * t ^ 2 * (1 - ρ)) := by
  let hQ := scaledPermanentGram_isHermitian E t
  have hsmall : s ^ 2 / t ^ 2 < 1 := lt_of_le_of_lt hρ hρone
  have hterm : ∀ i : Fin n,
      0 ≤ -Real.log (1 - hQ.eigenvalues i) ∧
        -Real.log (1 - hQ.eigenvalues i) ≤
          hQ.eigenvalues i / (1 - ρ) := by
    intro i
    have hq0 : 0 ≤ hQ.eigenvalues i := by
      simpa only [hQ] using
        scaledPermanentGram_eigenvalue_nonneg E ht.ne' i
    have hqρ : hQ.eigenvalues i ≤ ρ :=
      (scaledPermanentGram_eigenvalue_le h hs ht i).trans hρ
    have hq1 : hQ.eigenvalues i < 1 := lt_of_le_of_lt hqρ hρone
    have hden : 0 < 1 - ρ := sub_pos.mpr hρone
    have hlognonpos : Real.log (1 - hQ.eigenvalues i) ≤ 0 :=
      Real.log_nonpos (sub_pos.mpr hq1).le (by linarith)
    have hbase := Real.log_le_sub_one_of_pos
      (inv_pos.mpr (sub_pos.mpr hq1))
    have hqden : 1 - hQ.eigenvalues i ≠ 0 := (sub_pos.mpr hq1).ne'
    rw [Real.log_inv, show (1 - hQ.eigenvalues i)⁻¹ - 1 =
        hQ.eigenvalues i / (1 - hQ.eigenvalues i) by
          field_simp [hqden]
          all_goals ring] at hbase
    constructor
    · linarith
    · calc
        -Real.log (1 - hQ.eigenvalues i) ≤
            hQ.eigenvalues i / (1 - hQ.eigenvalues i) := by
          simpa [sub_eq_add_neg] using hbase
        _ ≤ hQ.eigenvalues i / (1 - ρ) := by
          gcongr
  have hrepr := permanentDeterminantPotential_eq_eigenvalue_sum
    h hs ht hsmall
  constructor
  · rw [hrepr]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ (hterm i).1)
  · rw [hrepr]
    calc
      (1 / 2 : ℝ) * ∑ i, -Real.log (1 - hQ.eigenvalues i) ≤
          (1 / 2 : ℝ) * ∑ i, hQ.eigenvalues i / (1 - ρ) := by
        gcongr with i
        exact (hterm i).2
      _ = Matrix.trace (scaledPermanentGram E t) / (2 * (1 - ρ)) := by
        rw [← Finset.sum_div]
        rw [hQ.trace_eq_sum_eigenvalues]
        simp only [div_eq_mul_inv, mul_inv_rev]
        norm_num
        ring
      _ = (∑ i, ∑ j, E i j ^ 2) /
          (2 * t ^ 2 * (1 - ρ)) := by
        rw [trace_scaledPermanentGram]
        field_simp [ht.ne', (sub_pos.mpr hρone).ne']
      _ ≤ C₀ * (n : ℝ) * s / (2 * t ^ 2 * (1 - ρ)) := by
        have hden : 0 < 2 * t ^ 2 * (1 - ρ) :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ht))
            (sub_pos.mpr hρone)
        exact div_le_div_of_nonneg_right
          (frobenius_sq_le_entry_mul_line h hC₀) hden.le

end LatinRectangles
