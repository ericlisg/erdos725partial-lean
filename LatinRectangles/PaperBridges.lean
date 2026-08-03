import LatinRectangles.MainTheorem
import LatinRectangles.PaperLineNorm
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Literal bridges to paper notation

This file packages consequences of the core finite estimates in the literal
forms used by several named statements in the paper.
-/

open Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace LatinRectangles

/-! ## First cluster coefficients -/

/-- The quadratic connected coefficient in the paper's trace notation. -/
theorem connectedPartitionCoefficient_two_eq_trace {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, E i j = 0)
    (hcol : ∀ j, ∑ i, E i j = 0) :
    connectedPartitionCoefficient E 2 =
      (1 / 2 : ℝ) * Matrix.trace (Eᵀ * E) := by
  rw [connectedPartitionCoefficient_two E hrow hcol]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-! ## The exact residual line norm -/

/-- The paper's maximum row/column line norm of the residual deviation is
exactly `2k`. -/
theorem matrixLineNorm_residualDeviation {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    matrixLineNorm (residualDeviation R) = 2 * (k : ℝ) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  apply le_antisymm
  · have hbound : matrixLineNormNNReal (residualDeviation R) ≤
        2 * (k : NNReal) := by
      unfold matrixLineNormNNReal
      apply max_le
      · apply Finset.sup_le
        intro i hi
        apply NNReal.coe_le_coe.mp
        simpa [matrixRowLineNormNNReal] using
          (residualDeviation_row_l1 hkn R i).le
      · apply Finset.sup_le
        intro j hj
        apply NNReal.coe_le_coe.mp
        simpa [matrixColumnLineNormNNReal] using
          (residualDeviation_column_l1 hkn R j).le
    simpa [matrixLineNorm] using (NNReal.coe_le_coe.mpr hbound)
  · let i : Fin n := ⟨0, hn⟩
    calc
      2 * (k : ℝ) = ∑ j, |residualDeviation R i j| :=
        (residualDeviation_row_l1 hkn R i).symm
      _ ≤ matrixLineNorm (residualDeviation R) :=
        matrix_row_l1_le_lineNorm (residualDeviation R) i

/-! ## The normalized Gram operator norm -/

/-- The sharp Euclidean operator-norm estimate for the centered incidence
matrix. -/
theorem centeredMatrix_l2OperatorNorm_le {k n : ℕ} (hn : 0 < n)
    (R : LatinRectangle k n) :
    ‖centeredMatrix R‖ ≤ (k : ℝ) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simpa [Matrix.toEuclideanLin_apply, abs_sq] using
    (centeredMatrix_mulVec_sq_sum_le_sharp hn R x.ofLp)

/-- In the paper's notation, the Euclidean operator norm of
`Q=CᵀC/(n-k)²` is at most `(k/(n-k))²`. -/
theorem normalizedGram_l2OperatorNorm_le {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) :
    ‖normalizedGram R‖ ≤
      ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ 2 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  let D : Matrix (Fin n) (Fin n) ℝ :=
    ((1 : ℝ) / (n - k : ℕ)) • centeredMatrix R
  have hfactor : normalizedGram R = Dᵀ * D := by
    simpa only [D] using normalizedGram_eq_scaled_transpose_mul hkn R
  have hstar : Dᵀ = Dᴴ := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial]
  have hC := centeredMatrix_l2OperatorNorm_le hn R
  have hD : ‖D‖ ≤ (k : ℝ) / ((n - k : ℕ) : ℝ) := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd)]
    calc
      1 / ((n - k : ℕ) : ℝ) * ‖centeredMatrix R‖ ≤
          1 / ((n - k : ℕ) : ℝ) * (k : ℝ) := by gcongr
      _ = (k : ℝ) / ((n - k : ℕ) : ℝ) := by ring
  rw [hfactor, hstar, Matrix.l2_opNorm_conjTranspose_mul_self]
  calc
    ‖D‖ * ‖D‖ = ‖D‖ ^ 2 := by ring
    _ ≤ ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg D) hD 2

/-! ## Codegree expectation -/

/-- The integer finite-sum mean identity rewritten as the uniform
expectation displayed in the paper. -/
theorem rectangleAverage_codegree_eq_mean {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    rectangleAverage (fun R : LatinRectangle k n ↦ codegree R a b) =
      meanCodegree k n := by
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hn1ne : (n : ℝ) - 1 ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hn1))
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by
    exact_mod_cast hcountNat.ne'
  have hsumInt := codegree_sum_mean (k := k) (n := n) a b hab
  have hsum := congrArg (fun z : ℤ ↦ (z : ℝ)) hsumInt
  push_cast at hsum
  simp_rw [codegreeNat_cast] at hsum
  unfold rectangleAverage meanCodegree
  field_simp [hcount, hn1ne]
  nlinarith

/-! ## Endpoint and all-range fourth-moment bounds -/

@[simp] theorem centeredMatrix_zero_height {n : ℕ}
    (R : LatinRectangle 0 n) : centeredMatrix R = 0 := by
  ext c s
  simp [centeredMatrix, usedMatrix, Used, indicator]

/-- At full height every entry of the centred incidence matrix vanishes. -/
theorem centeredMatrix_full_height {n : ℕ} (hn : 0 < n)
    (R : LatinRectangle n n) : centeredMatrix R = 0 := by
  have hsum := centeredMatrix_sq_sum hn R
  simp only [sub_self, mul_zero] at hsum
  have hrow (c : Fin n) :
      ∑ s, centeredMatrix R c s ^ 2 = 0 := by
    have hnonneg : ∀ c : Fin n, 0 ≤ ∑ s, centeredMatrix R c s ^ 2 :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ ↦ hnonneg c)).mp hsum c (Finset.mem_univ c)
  ext c s
  have hsquare : centeredMatrix R c s ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ ↦ sq_nonneg (centeredMatrix R c s))).mp (hrow c)
        s (Finset.mem_univ s)
  simpa using (sq_eq_zero_iff.mp hsquare)

theorem average_trace_gram_sq_zero_height (n : ℕ) :
    rectangleAverage (fun R : LatinRectangle 0 n ↦
      Matrix.trace (centeredGram R * centeredGram R)) = 0 := by
  have hfun : (fun R : LatinRectangle 0 n ↦
      Matrix.trace (centeredGram R * centeredGram R)) = fun _R ↦ 0 := by
    funext R
    simp [centeredGram]
  rw [hfun, rectangleAverage_const (Nat.zero_le n)]

theorem average_trace_gram_sq_full_height {n : ℕ} (hn : 0 < n) :
    rectangleAverage (fun R : LatinRectangle n n ↦
      Matrix.trace (centeredGram R * centeredGram R)) = 0 := by
  have hfun : (fun R : LatinRectangle n n ↦
      Matrix.trace (centeredGram R * centeredGram R)) = fun _R ↦ 0 := by
    funext R
    simp [centeredGram, centeredMatrix_full_height hn R]
  rw [hfun, rectangleAverage_const le_rfl]

/-- The paper's `O(nk²)` fourth-moment conclusion, with one explicit
constant, over the complete natural range `0 ≤ k ≤ n`. -/
theorem average_trace_gram_sq_le_four_mul_all {k n : ℕ} (hkn : k ≤ n) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      Matrix.trace (centeredGram R * centeredGram R)) ≤
      4 * (n : ℝ) * (k : ℝ) ^ 2 := by
  by_cases hk0 : k = 0
  · subst k
    rw [average_trace_gram_sq_zero_height]
    positivity
  by_cases hkeq : k = n
  · subst k
    have hn : 0 < n := Nat.pos_of_ne_zero hk0
    rw [average_trace_gram_sq_full_height hn]
    positivity
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkn' : k < n := lt_of_le_of_ne hkn hkeq
    have hbase := average_trace_gram_sq_le hk hkn'
    have hn2 : (2 : ℝ) ≤ n := by
      exact_mod_cast (lt_of_le_of_lt hk hkn')
    have hk0' : (0 : ℝ) ≤ k := by positivity
    have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn'.le
    have hd0 : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr hknR
    have hk1 : (k : ℝ) - 1 ≤ k := by linarith
    have hdle : (n : ℝ) - k ≤ n := by linarith
    have hfirst :
        (n : ℝ) * k * (k - 1) * (n - k) ≤
          (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      calc
        (n : ℝ) * k * (k - 1) * (n - k) ≤
            (n : ℝ) * k * k * n := by gcongr
        _ = (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    have hsecond :
        (k : ℝ) ^ 2 * (n - k) ^ 2 ≤
          (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      have hsq : ((n : ℝ) - k) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (k : ℝ))]
    have hnum :
        (n : ℝ) * k * (k - 1) * (n - k) +
            (k : ℝ) ^ 2 * (n - k) ^ 2 ≤
          2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by linarith
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    apply hbase.trans
    apply (div_le_iff₀ hden).2
    calc
      (n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2 ≤
          2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := hnum
      _ ≤ (4 * (n : ℝ) * (k : ℝ) ^ 2) * ((n : ℝ) - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
          (sq_nonneg (k : ℝ))]

/-! ## Uniform determinant-remainder rates -/

@[simp] theorem determinantRemainder_zero_height {n : ℕ}
    (R : LatinRectangle 0 n) : determinantRemainder R = 0 := by
  simp [determinantRemainder, determinantPotential, normalizedGram,
    centeredGram]

/-- The pointwise `O(k³/n³)` estimate in a concrete sparse range. -/
theorem determinantRemainder_pointwise_le_eight_mul_cube {k n : ℕ}
    (hn : 256 ≤ n) (hline : 64 * k ≤ n) (R : LatinRectangle k n) :
    0 ≤ determinantRemainder R ∧
      determinantRemainder R ≤
        8 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  have hkn : k < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hd : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast hdNat
  let x : ℝ := (k : ℝ) / (n - k : ℕ)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have htwo : 2 * k ≤ n - k := by omega
  have htwoR : 2 * (k : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast htwo
  have hxhalf : x ≤ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [div_le_iff₀ hd]
    nlinarith
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
    nlinarith [sq_nonneg x]
  have hxsmall : x ^ 2 < 1 := hx2.trans_lt (by norm_num)
  have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
    simpa only [x, div_pow] using hxsmall
  refine ⟨(determinantRemainder_nonneg_and_le hkn R hsmall).1, ?_⟩
  have hpoint := determinantRemainder_pointwise_le hkn R hsmall
  have hden : 0 < 4 * (1 - x ^ 2) := by nlinarith
  have hdenone : 1 ≤ 4 * (1 - x ^ 2) := by nlinarith
  have hnum0 : 0 ≤ x ^ 2 * x := mul_nonneg (sq_nonneg x) hx0
  have hratio : x ^ 2 * x / (4 * (1 - x ^ 2)) ≤ x ^ 2 * x := by
    rw [div_le_iff₀ hden]
    exact le_mul_of_one_le_right hnum0 hdenone
  have hDhalfNat : n ≤ 2 * (n - k) := by omega
  have hDhalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hDhalfNat
  have hxscale : x ≤ 2 * (k : ℝ) / n := by
    dsimp only [x]
    rw [div_le_div_iff₀ hd hnR]
    have hm := mul_le_mul_of_nonneg_right hDhalf
      (show (0 : ℝ) ≤ k by positivity)
    nlinarith
  have hx3scale := pow_le_pow_left₀ hx0 hxscale 3
  calc
    determinantRemainder R ≤
        x ^ 2 * x / (4 * (1 - x ^ 2)) := by
      simpa only [x, div_pow] using hpoint
    _ ≤ x ^ 2 * x := hratio
    _ = x ^ 3 := by ring
    _ ≤ (2 * (k : ℝ) / n) ^ 3 := hx3scale
    _ = 8 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by ring

/-- Elementary simplification of the exact averaged determinant-remainder
rational function. -/
theorem determinant_remainder_average_rational_le
    {N K : ℝ} (hK : 1 ≤ K) (hN : 256 ≤ N) (hline : 64 * K ≤ N) :
    ((N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2) /
        (N - 1)) /
      ((N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2))) ≤
        8 * K ^ 2 / N ^ 3 := by
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < N - K := by linarith
  have hDhalf : N / 2 ≤ N - K := by linarith
  have hdiffhalf : N ^ 2 / 2 ≤ (N - K) ^ 2 - K ^ 2 := by
    have hmul : N * (N / 2) ≤ N * (N - 2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    nlinarith
  have hDsq : N ^ 2 / 4 ≤ (N - K) ^ 2 := by
    nlinarith [sq_nonneg ((N - K) - N / 2)]
  let Q : ℝ := (N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2))
  have hQeq : Q = 4 * (N - K) ^ 2 * ((N - K) ^ 2 - K ^ 2) := by
    dsimp [Q]
    field_simp [hD0.ne']
  have hQ : N ^ 4 / 2 ≤ Q := by
    have hmul := mul_le_mul hDsq hdiffhalf
      (by positivity : 0 ≤ N ^ 2 / 2) (sq_nonneg (N - K))
    rw [hQeq]
    nlinarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity : 0 < N ^ 4 / 2) hQ
  let A : ℝ := N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2
  have hAone : N * K * (K - 1) * (N - K) ≤ N ^ 2 * K ^ 2 := by
    calc
      N * K * (K - 1) * (N - K) ≤ N * K * K * N := by
        gcongr <;> linarith
      _ = N ^ 2 * K ^ 2 := by ring
  have hAtwo : K ^ 2 * (N - K) ^ 2 ≤ N ^ 2 * K ^ 2 := by
    have hsq : (N - K) ^ 2 ≤ N ^ 2 := by nlinarith
    calc
      K ^ 2 * (N - K) ^ 2 ≤ K ^ 2 * N ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg K)
      _ = N ^ 2 * K ^ 2 := by ring
  have hA : A ≤ 2 * N ^ 2 * K ^ 2 := by
    dsimp [A]
    linarith
  have hNm1 : 0 < N - 1 := by linarith
  have hNumerator : A / (N - 1) ≤ 4 * N * K ^ 2 := by
    apply (div_le_iff₀ hNm1).2
    calc
      A ≤ 2 * N ^ 2 * K ^ 2 := hA
      _ ≤ (4 * N * K ^ 2) * (N - 1) := by
        have hm := mul_le_mul_of_nonneg_left
          (show N / 2 ≤ N - 1 by linarith)
          (show 0 ≤ 4 * N * K ^ 2 by positivity)
        nlinarith
  rw [show
    (N - K) ^ 4 * (4 * (1 - K ^ 2 / (N - K) ^ 2)) = Q by rfl,
    show N * K * (K - 1) * (N - K) + K ^ 2 * (N - K) ^ 2 = A by rfl]
  apply (div_le_iff₀ hQ0).2
  calc
    A / (N - 1) ≤ 4 * N * K ^ 2 := hNumerator
    _ = (8 * K ^ 2 / N ^ 3) * (N ^ 4 / 2) := by
      field_simp [hN0.ne']
      norm_num
    _ ≤ (8 * K ^ 2 / N ^ 3) * Q := by
      exact mul_le_mul_of_nonneg_left hQ (by positivity)

/-- The averaged `O(k²/n³)` estimate with an explicit constant. -/
theorem average_determinantRemainder_le_eight_mul_sq {k n : ℕ}
    (hk : 1 ≤ k) (hn : 256 ≤ n) (hline : 64 * k ≤ n) :
    0 ≤ rectangleAverage (fun R : LatinRectangle k n ↦
        determinantRemainder R) ∧
      rectangleAverage (fun R : LatinRectangle k n ↦
        determinantRemainder R) ≤
          8 * (k : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
  have hkn : k < n := by omega
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hklt : (k : ℝ) < (n - k : ℕ) := by
    exact_mod_cast (show k < n - k by omega)
  have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hd)]
    nlinarith
  constructor
  · apply rectangleAverage_nonneg
    intro R
    exact (determinantRemainder_nonneg_and_le hkn R hsmall).1
  · exact (average_determinantRemainder_le hk hkn hsmall).trans (by
      have hreal := determinant_remainder_average_rational_le
        (N := (n : ℝ)) (K := (k : ℝ))
        (by exact_mod_cast hk) (by exact_mod_cast hn)
        (by exact_mod_cast hline)
      simpa [Nat.cast_sub hkn.le] using hreal)

/-- Uniform pointwise remainder control throughout any sublinear range. -/
theorem eventually_determinantRemainder_pointwise_sublinear
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n, ∀ R : LatinRectangle k n,
      0 ≤ determinantRemainder R ∧
        determinantRemainder R ≤
          8 * (k : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop (256 : ℕ),
    eventually_sixtyFour_mul_le_of_sublinear K hK] with n hn hline
  intro k hk R
  exact determinantRemainder_pointwise_le_eight_mul_cube hn (by omega) R

/-- Uniform averaged remainder control throughout any sublinear range,
including the empty-height endpoint. -/
theorem eventually_average_determinantRemainder_sublinear
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k ≤ K n,
      0 ≤ rectangleAverage (fun R : LatinRectangle k n ↦
          determinantRemainder R) ∧
        rectangleAverage (fun R : LatinRectangle k n ↦
          determinantRemainder R) ≤
            8 * (k : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop (256 : ℕ),
    eventually_sixtyFour_mul_le_of_sublinear K hK] with n hn hline
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    have hfun : (fun R : LatinRectangle 0 n ↦ determinantRemainder R) =
        fun _R ↦ 0 := by
      funext R
      exact determinantRemainder_zero_height R
    rw [hfun, rectangleAverage_const (Nat.zero_le n)]
    norm_num
  · exact average_determinantRemainder_le_eight_mul_sq
      (Nat.one_le_iff_ne_zero.mpr hk0) hn (by omega)

end LatinRectangles
