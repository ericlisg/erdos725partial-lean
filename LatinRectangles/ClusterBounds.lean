import LatinRectangles.BrokenCircuit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Absolute bounds for hard-core cluster coefficients

This file turns the finite Penrose inequality into a geometric majorant for
the ordered connected-graph coefficients.  The tree count presently used in
the development is the elementary root-parent bound `r^r`; Stirling's lower
bound for `r!` then loses only the harmless absolute base `3`.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The absolute ordered `r`-cluster contribution, including the factor
`1/r!`. -/
noncomputable def absoluteClusterTerm {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ) (r : ℕ) : ℝ :=
  (1 / (r.factorial : ℝ)) *
    ∑ x : Fin r → α,
      |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
        ∏ i, a (x i)

theorem absoluteClusterTerm_nonneg {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    (ha : ∀ x, 0 ≤ a x) (r : ℕ) :
    0 ≤ absoluteClusterTerm R hR a r := by
  unfold absoluteClusterTerm
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i hi ↦ ha (x i))

/-- A convenient real form of the factorial estimate needed below. -/
theorem pow_self_le_factorial_mul_three_pow (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) ^ r ≤ (r.factorial : ℝ) * 3 ^ r := by
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * r) := by
    rw [Real.one_le_sqrt]
    have hpi : 1 ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    have hrR : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    calc
      (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ 2 * Real.pi * r := by gcongr
  have hstirling := Stirling.le_factorial_stirling r
  have hbase0 : 0 ≤ (r : ℝ) / Real.exp 1 := by positivity
  have hsmall : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
    calc
      ((r : ℝ) / Real.exp 1) ^ r ≤
          Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r := by
        nlinarith [pow_nonneg hbase0 r]
      _ ≤ (r.factorial : ℝ) := hstirling
  have hexp : (Real.exp 1) ^ r ≤ (3 : ℝ) ^ r := by
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le r
  calc
    (r : ℝ) ^ r = (((r : ℝ) / Real.exp 1) ^ r) * (Real.exp 1) ^ r := by
      rw [div_pow]
      field_simp
    _ ≤ (r.factorial : ℝ) * 3 ^ r :=
      mul_le_mul hsmall hexp (pow_nonneg (Real.exp_pos 1).le r)
        (Nat.cast_nonneg r.factorial)

/-- Unconditional geometric majorant for each nonempty cluster term. -/
theorem absoluteClusterTerm_le_geometric {α : Type*} [Fintype α]
    {r : ℕ} (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hr : 1 ≤ r) :
    absoluteClusterTerm R hR a r ≤ 3 * W * (3 * Δ) ^ (r - 1) := by
  have hW0 : 0 ≤ W :=
    (Finset.sum_nonneg fun x hx ↦ ha x).trans hW
  have hsum := ursellActivitySum_le_pow_unconditional
    R hR a ha hW hΔ hΔ0 hr
  have hfac : 0 < (r.factorial : ℝ) := by positivity
  have hratio : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ 3 ^ r := by
    rw [div_le_iff₀ hfac]
    simpa [mul_comm] using pow_self_le_factorial_mul_three_pow r hr
  unfold absoluteClusterTerm
  calc
    (1 / (r.factorial : ℝ)) *
        (∑ x : Fin r → α,
          |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
            ∏ i, a (x i)) ≤
      (1 / (r.factorial : ℝ)) *
        ((r : ℝ) ^ r * (W * Δ ^ (r - 1))) := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) *
        (W * Δ ^ (r - 1)) := by ring
    _ ≤ 3 ^ r * (W * Δ ^ (r - 1)) := by
      exact mul_le_mul_of_nonneg_right hratio (mul_nonneg hW0 (by positivity))
    _ = 3 * W * (3 * Δ) ^ (r - 1) := by
      have hthree : (3 : ℝ) ^ r = 3 * 3 ^ (r - 1) := by
        calc
          (3 : ℝ) ^ r = 3 ^ ((r - 1) + 1) := by
            congr 1
            omega
          _ = 3 * 3 ^ (r - 1) := by
            rw [pow_succ']
      calc
        (3 : ℝ) ^ r * (W * Δ ^ (r - 1)) =
            (3 * 3 ^ (r - 1)) * (W * Δ ^ (r - 1)) :=
          congrArg (fun q : ℝ ↦ q * (W * Δ ^ (r - 1))) hthree
        _ = 3 * W * (3 * Δ) ^ (r - 1) := by
          rw [mul_pow]
          ring

/-- Absolute convergence of the connected cluster series whenever the
geometric majorant has ratio strictly below one. -/
theorem summable_absoluteClusterTerm {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : Symmetric R) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity R a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hq : 3 * Δ < 1) :
    Summable (fun r : ℕ ↦ absoluteClusterTerm R hR a (r + 1)) := by
  have hqabs : |3 * Δ| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hΔ0)]
    exact hq
  have hgeom : Summable (fun r : ℕ ↦ 3 * W * (3 * Δ) ^ r) := by
    exact (summable_geometric_of_norm_lt_one hqabs).mul_left (3 * W)
  apply Summable.of_nonneg_of_le _ _ hgeom
  · intro r
    exact absoluteClusterTerm_nonneg R hR a ha (r + 1)
  · intro r
    simpa using absoluteClusterTerm_le_geometric R hR a ha hW hΔ hΔ0
      (show 1 ≤ r + 1 by omega)

/-- A finite tail estimate, stated without any appeal to rearranging an
infinite series. -/
theorem sum_absoluteClusterTerm_tail_le {α : Type*} [Fintype α]
    (Rrel : α → α → Prop) (hR : Symmetric Rrel) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity Rrel a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) {N M : ℕ} (hN : 1 ≤ N) :
    (∑ r ∈ Finset.Icc N M, absoluteClusterTerm Rrel hR a r) ≤
      ∑ r ∈ Finset.Icc N M, 3 * W * (3 * Δ) ^ (r - 1) := by
  apply Finset.sum_le_sum
  intro r hrmem
  exact absoluteClusterTerm_le_geometric Rrel hR a ha hW hΔ hΔ0
    (hN.trans (Finset.mem_Icc.mp hrmem).1)

/-- Infinite tail bound in the indexing used by the paper: the left side is
the sum over all cluster sizes `r > N`.  The constant `6` (instead of the
paper's `4`) only reflects the deliberately elementary `r^r` tree-count
bound; no hypothesis or asymptotic notation is hidden in the statement. -/
theorem tsum_absoluteClusterTerm_tail_le {α : Type*} [Fintype α]
    (Rrel : α → α → Prop) (hR : Symmetric Rrel) (a : α → ℝ)
    {W Δ : ℝ} (ha : ∀ x, 0 ≤ a x) (hW : ∑ x, a x ≤ W)
    (hΔ : ∀ y, relationNeighbourActivity Rrel a y ≤ Δ)
    (hΔ0 : 0 ≤ Δ) (hqhalf : 3 * Δ ≤ (1 / 2 : ℝ)) (N : ℕ) :
    (∑' k : ℕ, absoluteClusterTerm Rrel hR a (N + k + 1)) ≤
      6 * W * (3 * Δ) ^ N := by
  let q : ℝ := 3 * Δ
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqhalf' : q ≤ (1 / 2 : ℝ) := by simpa [q] using hqhalf
  have hqlt : q < 1 := lt_of_le_of_lt hqhalf' (by norm_num)
  have hW0 : 0 ≤ W :=
    (Finset.sum_nonneg fun x hx ↦ ha x).trans hW
  let major : ℕ → ℝ := fun k ↦
    (3 * W * q ^ N) * (1 / 2 : ℝ) ^ k
  have hmajorSummable : Summable major := by
    exact (summable_geometric_of_norm_lt_one
      (show |(1 / 2 : ℝ)| < 1 by norm_num)).mul_left (3 * W * q ^ N)
  have hpointwise : ∀ k : ℕ,
      absoluteClusterTerm Rrel hR a (N + k + 1) ≤ major k := by
    intro k
    have hcluster := absoluteClusterTerm_le_geometric Rrel hR a
      ha hW hΔ hΔ0 (show 1 ≤ N + k + 1 by omega)
    have hpow : q ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ hq0 hqhalf' k
    calc
      absoluteClusterTerm Rrel hR a (N + k + 1) ≤
          3 * W * (3 * Δ) ^ (N + k + 1 - 1) := hcluster
      _ = (3 * W * q ^ N) * q ^ k := by
        simp only [q]
        rw [show N + k + 1 - 1 = N + k by omega, pow_add]
        ring
      _ ≤ (3 * W * q ^ N) * (1 / 2 : ℝ) ^ k := by
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (by norm_num) hW0) (pow_nonneg hq0 N))
      _ = major k := rfl
  have htailSummable : Summable
      (fun k : ℕ ↦ absoluteClusterTerm Rrel hR a (N + k + 1)) := by
    apply Summable.of_nonneg_of_le
      (fun k ↦ absoluteClusterTerm_nonneg Rrel hR a ha (N + k + 1))
      hpointwise hmajorSummable
  calc
    (∑' k : ℕ, absoluteClusterTerm Rrel hR a (N + k + 1)) ≤
        ∑' k : ℕ, major k :=
      Summable.tsum_le_tsum hpointwise htailSummable hmajorSummable
    _ = 6 * W * q ^ N := by
      change (∑' k : ℕ, (3 * W * q ^ N) * (1 / 2 : ℝ) ^ k) = _
      rw [tsum_mul_left,
        tsum_geometric_of_norm_lt_one
          (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)]
      norm_num
      ring
    _ = 6 * W * (3 * Δ) ^ N := rfl

end LatinRectangles
