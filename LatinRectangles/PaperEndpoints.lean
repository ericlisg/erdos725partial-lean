import LatinRectangles.MainTheorem
import LatinRectangles.PointwiseResidualPermanent

/-!
# Literal endpoints for the paper's probabilistic statements

The core development uses finite uniform averages throughout.  This file
records several conclusions in the literal forms displayed in the paper:
the variance upper bound, a fixed-pair fourth-moment identity, and the
unconditional uniform one-row `L¹` estimate and ratio consequence.
-/

open Filter
open scoped BigOperators Matrix Topology

namespace LatinRectangles

/-- Relabel the columns of a Latin rectangle by a permutation. -/
def relabelColumns {k n : ℕ} (p : Equiv.Perm (Fin n))
    (R : LatinRectangle k n) : LatinRectangle k n where
  row i := p.trans (R.row i)
  compatible i j hij c := R.compatible i j hij (p c)

/-- Column relabelling is a bijection of the finite rectangle ensemble. -/
def relabelColumnsEquiv (k : ℕ) {n : ℕ} (p : Equiv.Perm (Fin n)) :
    LatinRectangle k n ≃ LatinRectangle k n where
  toFun := relabelColumns p
  invFun := relabelColumns p.symm
  left_inv R := by
    apply LatinRectangle.ext
    funext i
    apply Equiv.ext
    intro c
    simp [relabelColumns]
  right_inv R := by
    apply LatinRectangle.ext
    funext i
    apply Equiv.ext
    intro c
    simp [relabelColumns]

theorem used_relabelColumns_iff {k n : ℕ} (p : Equiv.Perm (Fin n))
    (R : LatinRectangle k n) (c s : Fin n) :
    Used (relabelColumns p R) c s ↔ Used R (p c) s := by
  rfl

theorem usedMatrix_relabelColumns {k n : ℕ} (p : Equiv.Perm (Fin n))
    (R : LatinRectangle k n) (c s : Fin n) :
    usedMatrix (relabelColumns p R) c s = usedMatrix R (p c) s := by
  simp only [usedMatrix, used_relabelColumns_iff]

theorem codegree_relabelColumns {k n : ℕ} (p : Equiv.Perm (Fin n))
    (R : LatinRectangle k n) (a b : Fin n) :
    codegree (relabelColumns p R) a b = codegree R (p a) (p b) := by
  simp [codegree, usedMatrix_relabelColumns]

/-- A concrete permutation carrying one ordered pair of distinct columns to
another. -/
def orderedPairRelabel {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.swap c a).trans (Equiv.swap (Equiv.swap c a d) b)

theorem orderedPairRelabel_apply_left {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    orderedPairRelabel a b c d c = a := by
  have hda : Equiv.swap c a d ≠ a := by
    intro h
    apply hcd
    apply (Equiv.swap c a).injective
    simpa using h.symm
  simp only [orderedPairRelabel, Equiv.trans_apply, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · exact fun h ↦ hda h.symm
  · exact hab

theorem orderedPairRelabel_apply_right {n : ℕ} {a b c d : Fin n}
    (_hcd : c ≠ d) :
    orderedPairRelabel a b c d d = b := by
  simp [orderedPairRelabel]

/-- The centered-codegree second moment is the same for every ordered pair
of distinct columns. -/
theorem rectangleAverage_codegree_centered_sq_pair_eq {k n : ℕ}
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      (codegree R a b - meanCodegree k n) ^ 2) =
    rectangleAverage (fun R : LatinRectangle k n ↦
      (codegree R c d - meanCodegree k n) ^ 2) := by
  let p := orderedPairRelabel a b c d
  have hpc : p c = a := orderedPairRelabel_apply_left hab hcd
  have hpd : p d = b := orderedPairRelabel_apply_right hcd
  have hpia : p.symm a = c := by
    simpa using (congrArg p.symm hpc).symm
  have hpib : p.symm b = d := by
    simpa using (congrArg p.symm hpd).symm
  unfold rectangleAverage
  congr 1
  symm
  apply Fintype.sum_equiv (relabelColumnsEquiv k p.symm)
  intro R
  change (codegree R c d - meanCodegree k n) ^ 2 =
    (codegree (relabelColumns p.symm R) a b - meanCodegree k n) ^ 2
  rw [codegree_relabelColumns, hpia, hpib]

theorem codegree_centered_sq_sum_pair_eq {k n : ℕ}
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ R : LatinRectangle k n,
      (codegree R a b - meanCodegree k n) ^ 2) =
    ∑ R : LatinRectangle k n,
      (codegree R c d - meanCodegree k n) ^ 2 := by
  let p := orderedPairRelabel a b c d
  have hpc : p c = a := orderedPairRelabel_apply_left hab hcd
  have hpd : p d = b := orderedPairRelabel_apply_right hcd
  have hpia : p.symm a = c := by
    simpa using (congrArg p.symm hpc).symm
  have hpib : p.symm b = d := by
    simpa using (congrArg p.symm hpd).symm
  symm
  apply Fintype.sum_equiv (relabelColumnsEquiv k p.symm)
  intro R
  change (codegree R c d - meanCodegree k n) ^ 2 =
    (codegree (relabelColumns p.symm R) a b - meanCodegree k n) ^ 2
  rw [codegree_relabelColumns, hpia, hpib]

/-- The standalone variance upper bound obtained by dropping the
nonnegative blocker defect. -/
theorem codegree_variance_le {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      (codegree R a b - meanCodegree k n) ^ 2) ≤
      (k : ℝ) * (k - 1) * (n - k) / ((n : ℝ) - 1) ^ 2 := by
  rw [codegree_variance_defect hk hkn a b hab]
  have hblock : 0 ≤ rectangleAverage (fun R : LatinRectangle k n ↦
      (blockerCount R a b : ℝ)) :=
    rectangleAverage_nonneg _ (fun _ ↦ by positivity)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (lt_of_le_of_lt hk hkn))
  have hquot : 0 ≤ rectangleAverage (fun R : LatinRectangle k n ↦
      (blockerCount R a b : ℝ)) / ((n : ℝ) - 1) :=
    div_nonneg hblock hn1.le
  linarith

/-- The exact expected fourth Schatten moment in terms of the blocker
statistic for any fixed ordered pair of distinct columns. -/
theorem average_trace_gram_sq_fixed_pair_blocker {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      Matrix.trace (centeredGram R * centeredGram R)) =
      ((n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) -
        (n : ℝ) * rectangleAverage (fun R : LatinRectangle k n ↦
          (blockerCount R a b : ℝ)) := by
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by
    exact_mod_cast hcountNat.ne'
  let V : LatinRectangle k n → Fin n → Fin n → ℝ := fun R c d ↦
    (codegree R c d - meanCodegree k n) ^ 2
  let D : ℝ :=
    (k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 / ((n : ℝ) - 1)
  let S : ℝ := ∑ R : LatinRectangle k n, V R a b
  have hpair : ∀ (c : Fin n) (d : Fin n), c ≠ d →
      (∑ R : LatinRectangle k n, V R c d) = S := by
    intro c d hcd
    dsimp only [V, S]
    exact (codegree_centered_sq_sum_pair_eq hab hcd).symm
  have htrace :
      (∑ R : LatinRectangle k n,
        Matrix.trace (centeredGram R * centeredGram R)) =
        (∑ c : Fin n, ∑ d ∈ Finset.univ.erase c,
          ∑ R : LatinRectangle k n, V R c d) +
          (rectangleCount k n : ℝ) * D := by
    calc
      (∑ R : LatinRectangle k n,
          Matrix.trace (centeredGram R * centeredGram R)) =
          ∑ R : LatinRectangle k n,
            ((∑ c : Fin n, ∑ d ∈ Finset.univ.erase c, V R c d) + D) := by
        apply Finset.sum_congr rfl
        intro R _
        simpa only [V, D] using trace_gram_sq_codegree_identity hn1 R
      _ = (∑ R : LatinRectangle k n,
            ∑ c : Fin n, ∑ d ∈ Finset.univ.erase c, V R c d) +
          ∑ _R : LatinRectangle k n, D := by
        rw [Finset.sum_add_distrib]
      _ = (∑ c : Fin n, ∑ d ∈ Finset.univ.erase c,
            ∑ R : LatinRectangle k n, V R c d) +
          ∑ _R : LatinRectangle k n, D := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
      _ = _ := by
        simp [rectangleCount]
  have hpairs :
      (∑ c : Fin n, ∑ d ∈ Finset.univ.erase c,
        ∑ R : LatinRectangle k n, V R c d) =
        (n : ℝ) * ((n : ℝ) - 1) * S := by
    calc
      (∑ c : Fin n, ∑ d ∈ Finset.univ.erase c,
          ∑ R : LatinRectangle k n, V R c d) =
          ∑ c : Fin n, ∑ _d ∈ Finset.univ.erase c, S := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d hd
        exact hpair c d (Finset.ne_of_mem_erase hd).symm
      _ = (n : ℝ) * ((n : ℝ) - 1) * S := by
        simp only [Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        push_cast [Nat.cast_sub hn1.le]
        ring
  rw [rectangleAverage, htrace, hpairs]
  dsimp only [S, V, D]
  rw [codegree_centered_sq_sum_variance_defect hk hkn a b hab]
  unfold rectangleAverage
  have hn1ne : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hn1))
  field_simp [hcount, hn1ne]
  ring

/-- The fixed-pair identity immediately yields the paper's fourth-moment
upper bound by discarding the nonnegative blocker term. -/
theorem average_trace_gram_sq_fixed_pair_le {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      Matrix.trace (centeredGram R * centeredGram R)) ≤
      ((n : ℝ) * k * (k - 1) * (n - k) +
        (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) := by
  rw [average_trace_gram_sq_fixed_pair_blocker hk hkn a b hab]
  have hblock : 0 ≤ rectangleAverage (fun R : LatinRectangle k n ↦
      (blockerCount R a b : ℝ)) :=
    rectangleAverage_nonneg _ (fun _ ↦ by positivity)
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- An explicit uniform version of
`E tr((CᵀC)²) = O(n k²)` throughout the nondegenerate range. -/
theorem average_trace_gram_sq_le_four_mul {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      Matrix.trace (centeredGram R * centeredGram R)) ≤
      4 * (n : ℝ) * (k : ℝ) ^ 2 := by
  have hbase := average_trace_gram_sq_le hk hkn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (lt_of_le_of_lt hk hkn)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hd0 : (0 : ℝ) ≤ (n : ℝ) - k :=
    sub_nonneg.mpr (by exact_mod_cast hkn.le)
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
  have hsimplify :
      ((n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) ≤
        4 * (n : ℝ) * (k : ℝ) ^ 2 := by
    apply (div_le_iff₀ hden).2
    calc
      (n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2 ≤
          2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := hnum
      _ ≤ (4 * (n : ℝ) * (k : ℝ) ^ 2) * ((n : ℝ) - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
          (sq_nonneg (k : ℝ))]
  exact hbase.trans hsimplify

@[simp] theorem pointwiseNormalizedExtension_zero {n : ℕ}
    (R : LatinRectangle 0 n) :
    pointwiseNormalizedExtension R = 1 := by
  have hR : R = empty n := latinRectangle_zero_unique n R
  subst R
  simp [pointwiseNormalizedExtension, extensionCount_empty, oneRowFactor,
    Nat.factorial_ne_zero]

/-- Finite `L¹` one-row rigidity from the fixed-scale residual estimate.
This is the averaged statement whose ratio consequence alone was previously
used by the telescope. -/
theorem average_pointwiseNormalizedExtension_sub_one_le_of_fixedT_polynomial_all
    {k n : ℕ} (hn : 1024 ≤ n) (hline : 64 * k ≤ n)
    {Cfix : ℝ} (hCfix : 0 ≤ Cfix)
    (hfix : UniformResidualFixedTMatchingApproximation k n Cfix) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      |pointwiseNormalizedExtension R - 1|) ≤
      oneStepMainConstant Cfix * (k : ℝ) / (n : ℝ) ^ 2 := by
  by_cases hk0 : k = 0
  · subst k
    have hfun : (fun R : LatinRectangle 0 n ↦
        |pointwiseNormalizedExtension R - 1|) = fun _R ↦ 0 := by
      funext R
      simp
    rw [hfun, rectangleAverage_const (Nat.zero_le n)]
    simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkn : k < n := by omega
    have hd : (0 : ℝ) < (n - k : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hkn
    have hklt : (k : ℝ) < (n - k : ℕ) := by
      exact_mod_cast (show k < n - k by omega)
    have hsmall : (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos hd)]
      nlinarith
    have hbase := average_pointwiseNormalizedExtension_sub_one_le
      (k := k) (n := n) (by omega : 256 ≤ n) hline hCfix hfix
    have hU := average_determinantRemainder_le hk hkn hsmall
    have htail := gamma_geometric_error_le_inv_sq (k := k) hn
    have hrem := two_mul_determinant_remainder_explicit_le
      hk (by omega : 256 ≤ n) hline
    calc
      rectangleAverage (fun R : LatinRectangle k n ↦
          |pointwiseNormalizedExtension R - 1|) ≤
        (Cfix * (2 * k) / (n : ℝ) ^ 2 +
          8000 * (2 * k) / (n : ℝ) ^ 2 +
            (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
          2 * rectangleAverage (fun R : LatinRectangle k n ↦
            determinantRemainder R) := hbase
      _ ≤ (Cfix * (2 * k) / (n : ℝ) ^ 2 +
          8000 * (2 * k) / (n : ℝ) ^ 2 +
            (n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
          2 *
            (((((n : ℝ) * k * (k - 1) * (n - k) +
                (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
              (((n - k : ℕ) : ℝ) ^ 4 *
                (4 * (1 - (k : ℝ) ^ 2 /
                  ((n - k : ℕ) : ℝ) ^ 2))))) := by
        gcongr
      _ = (2 * Cfix + 16000) * ((k : ℝ) / (n : ℝ) ^ 2) +
          ((n : ℝ) * (2 * k) * (255 / 256 : ℝ) ^ n) +
          2 *
            (((((n : ℝ) * k * (k - 1) * (n - k) +
                (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1)) /
              (((n - k : ℕ) : ℝ) ^ 4 *
                (4 * (1 - (k : ℝ) ^ 2 /
                  ((n - k : ℕ) : ℝ) ^ 2))))) := by ring
      _ ≤ (2 * Cfix + 16000) * ((k : ℝ) / (n : ℝ) ^ 2) +
          (2 * (1024 : ℝ) ^ 3) * (k : ℝ) / (n : ℝ) ^ 2 +
          (k : ℝ) / (n : ℝ) ^ 2 := by
        gcongr
      _ = oneStepMainConstant Cfix * (k : ℝ) / (n : ℝ) ^ 2 := by
        unfold oneStepMainConstant
        ring

theorem tendsto_succ_height_ratio_of_sublinear
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ((K n + 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have hone : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))
      atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  simpa [Nat.cast_add, add_div] using hK.add hone

/-- The connected-prefix theorem supplies the old fixed-scale input
unconditionally; this public wrapper is useful for paper-level corollaries. -/
theorem eventual_uniformResidualFixedTMatchingApproximation
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m ∈ Finset.range (K n),
      UniformResidualFixedTMatchingApproximation m n
        conditionalResidualFixedTConstant := by
  have hraw :=
    eventually_uniformResidualFixedTMatchingApproximation_of_decomposition
      K hK (eventualResidualFixedTErrorDecomposition K hK)
  simpa only [conditionalResidualFixedTConstant] using hraw

/-- The paper's unconditional one-row extension rigidity theorem, literally
in uniform `L¹` form for every `m ≤ K(n)`. -/
theorem one_row_extension_rigidity
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m ≤ K n,
      rectangleAverage (fun R : LatinRectangle m n ↦
        |pointwiseNormalizedExtension R - 1|) ≤
        conditionalOneStepConstant * (m : ℝ) / (n : ℝ) ^ 2 := by
  let Kplus : ℕ → ℕ := fun n ↦ K n + 1
  have hKplus : Tendsto
      (fun n : ℕ ↦ (Kplus n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Kplus] using tendsto_succ_height_ratio_of_sublinear K hK
  have hline := eventually_sixtyFour_mul_le_of_sublinear Kplus hKplus
  have hfix := eventual_uniformResidualFixedTMatchingApproximation Kplus hKplus
  filter_upwards [eventually_ge_atTop (1024 : ℕ), hline, hfix]
      with n hn hlinen hfixn
  intro m hm
  have hmrange : m ∈ Finset.range (Kplus n) := by
    exact Finset.mem_range.mpr (by simpa only [Kplus] using Nat.lt_succ_of_le hm)
  have hmline : 64 * m ≤ n := by
    exact le_trans (Nat.mul_le_mul_left 64 (Nat.le_succ_of_le hm)) hlinen
  have hL1 :=
    average_pointwiseNormalizedExtension_sub_one_le_of_fixedT_polynomial_all
      hn hmline conditionalResidualFixedTConstant_nonneg (hfixn m hmrange)
  simpa only [conditionalOneStepConstant] using hL1

/-- Ratio consequence of `one_row_extension_rigidity`, in the exact
normalization used in the paper. -/
theorem one_row_extension_ratio
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m ≤ K n,
      |extensionRatio m n / oneRowFactor m n - 1| ≤
        conditionalOneStepConstant * (m : ℝ) / (n : ℝ) ^ 2 := by
  have hlt := eventually_lt_self_of_sublinear K hK
  filter_upwards [one_row_extension_rigidity K hK, hlt]
      with n hL1 hKn
  intro m hm
  have hmn : m < n := lt_of_le_of_lt hm hKn
  have hratio := extension_ratio_relative_error_le_average_abs hmn
  simpa only [extensionRatio] using hratio.trans (hL1 m hm)

/-- The bracket notation in the paper: the exact ratio equals its main
factor times `1 + ε`, with a uniform explicit error bound. -/
theorem one_row_extension_ratio_formula
    (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m ≤ K n, ∃ ε : ℝ,
      extensionRatio m n = oneRowFactor m n * (1 + ε) ∧
        |ε| ≤ conditionalOneStepConstant * (m : ℝ) / (n : ℝ) ^ 2 := by
  filter_upwards [one_row_extension_ratio K hK,
      eventually_lt_self_of_sublinear K hK] with n hratio hKn
  intro m hm
  let ε : ℝ := extensionRatio m n / oneRowFactor m n - 1
  have hmn : m < n := lt_of_le_of_lt hm hKn
  have hB : oneRowFactor m n ≠ 0 := (oneRowFactor_pos hmn).ne'
  refine ⟨ε, ?_, hratio m hm⟩
  dsimp only [ε]
  field_simp [hB]
  ring

end LatinRectangles
