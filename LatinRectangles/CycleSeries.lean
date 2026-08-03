import LatinRectangles.PermanentDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The convergent determinant cycle series

This file formalizes the analytic half of the zero-excess cycle
resummation.  Each Gram eigenvalue contributes the Taylor series for
`-log (1-x)`; the finite eigenvalue sum is interchanged with the infinite
series by an explicit induction over the finite index set.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The degree `2(m+1)` term in the determinant cycle series, written in
the fixed Gram spectrum. -/
noncomputable def permanentCycleSeriesTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n,
    (permanentGramEigenvalue E i / t ^ 2) ^ (m + 1) / (m + 1)

/-- Trace of every Gram power is the corresponding power sum of the fixed
Hermitian eigenvalues. -/
theorem trace_permanentGram_pow_eq_sum_eigenvalue_pow {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix.trace ((permanentGram E) ^ m) =
      ∑ i : Fin n, (permanentGramEigenvalue E i) ^ m := by
  let G : Matrix (Fin n) (Fin n) ℝ := permanentGram E
  let hG := permanentGram_isHermitian E
  let U : Matrix (Fin n) (Fin n) ℝ := hG.eigenvectorUnitary
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have hUstar : U * star U = 1 := by
    simpa only [U] using
      (Unitary.coe_mul_star_self hG.eigenvectorUnitary)
  have hstarU : star U * U = 1 := by
    simpa only [U] using
      (Unitary.coe_star_mul_self hG.eigenvectorUnitary)
  have hspectral : G = U * A * star U := by
    simpa only [G, U, A] using hG.spectral_theorem
  have hpow : ∀ q : ℕ, G ^ q = U * (A ^ q) * star U := by
    intro q
    induction q with
    | zero =>
        simp only [pow_zero]
        simpa [Matrix.mul_assoc] using hUstar.symm
    | succ q ih =>
        rw [pow_succ, ih, hspectral]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U (A * star U)]
        rw [hstarU]
        simp only [Matrix.one_mul]
        rw [← Matrix.mul_assoc (A ^ q) A (star U), ← pow_succ]
  rw [show permanentGram E = G by rfl, hpow]
  rw [Matrix.trace_mul_cycle U (A ^ m) (star U), hstarU,
    Matrix.one_mul]
  simp only [A, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- The eigenvalue term is exactly the trace-of-powers cycle term appearing
in the paper. -/
theorem permanentCycleSeriesTerm_eq_trace {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (m : ℕ) :
    permanentCycleSeriesTerm E t m =
      Matrix.trace ((scaledPermanentGram E t) ^ (m + 1)) /
        (2 * (m + 1 : ℝ)) := by
  rw [permanentCycleSeriesTerm, scaledPermanentGram, smul_pow,
    Matrix.trace_smul, trace_permanentGram_pow_eq_sum_eigenvalue_pow]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_pow]
  have hbase : permanentGramEigenvalue E i / t ^ 2 =
      (1 / t ^ 2) * permanentGramEigenvalue E i := by ring
  rw [← hbase]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hm]

/-- Exact summation of the eigenvalue cycle series. -/
theorem hasSum_permanentCycleSeriesTerm {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hsmall : ∀ i : Fin n,
      |permanentGramEigenvalue E i / t ^ 2| < 1) :
    HasSum (permanentCycleSeriesTerm E t) (permanentEigenPotential E t) := by
  classical
  let term : Fin n → ℕ → ℝ := fun i m ↦
    (permanentGramEigenvalue E i / t ^ 2) ^ (m + 1) / (m + 1)
  let value : Fin n → ℝ := fun i ↦
    -Real.log (1 - permanentGramEigenvalue E i / t ^ 2)
  have hi : ∀ i : Fin n, HasSum (term i) (value i) := by
    intro i
    exact Real.hasSum_pow_div_log_of_abs_lt_one (hsmall i)
  have hfinite : ∀ S : Finset (Fin n),
      HasSum (fun m : ℕ ↦ ∑ i ∈ S, term i m) (∑ i ∈ S, value i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _m : ℕ ↦ (0 : ℝ)) 0)
    | @insert i S hiS ih =>
        simpa only [Finset.sum_insert hiS] using (hi i).add ih
  have hall := hfinite (Finset.univ : Finset (Fin n))
  have hscaled := hall.mul_left (1 / 2 : ℝ)
  simpa only [permanentCycleSeriesTerm, permanentEigenPotential, term,
    value, Finset.sum_filter, Finset.mem_univ, ↓reduceIte] using hscaled

/-- The small-line hypotheses imply the scalar radius conditions in the
preceding theorem. -/
theorem hasSum_permanentCycleSeriesTerm_of_smallLine {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    HasSum (permanentCycleSeriesTerm E t) (permanentEigenPotential E t) := by
  apply hasSum_permanentCycleSeriesTerm
  intro i
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hnonneg : 0 ≤ permanentGramEigenvalue E i / t ^ 2 :=
    div_nonneg (permanentGramEigenvalue_nonneg E i) ht2.le
  rw [abs_of_nonneg hnonneg]
  calc
    permanentGramEigenvalue E i / t ^ 2 ≤ s ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_right (permanentGramEigenvalue_le h hs i) ht2.le
    _ < 1 := hsmall

/-- The same series sums to the log-determinant potential itself. -/
theorem hasSum_permanentCycleSeriesTerm_determinant {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s)
    (ht : 0 < t) (hsmall : s ^ 2 / t ^ 2 < 1) :
    HasSum (permanentCycleSeriesTerm E t)
      (permanentDeterminantPotential E t) := by
  rw [permanentDeterminantPotential_eq_gramEigenvalue_sum h hs ht hsmall]
  exact hasSum_permanentCycleSeriesTerm_of_smallLine h hs ht hsmall

end LatinRectangles
