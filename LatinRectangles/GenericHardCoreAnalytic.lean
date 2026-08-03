import LatinRectangles.PaperClusterBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generic analytic hard-core cluster identity

For a finite polymer type with symmetric reflexive incompatibility, this
module promotes the exact moment--cumulant recurrence to an analytic
identity at unit activity scale.  The convergence hypothesis is exactly
the paper's `exp 1 * Δ < 1`.
-/

open scoped BigOperators

namespace LatinRectangles

variable {alpha : Type*} [Fintype alpha]

/-- The paper's geometric ratio `e Δ`. -/
noncomputable def hardCorePaperRatio (Delta : ℝ) : ℝ :=
  Real.exp 1 * Delta

/-- An explicit open radius containing `[0,1]` when `e Δ < 1`, and still
strictly inside the disk of convergence. -/
noncomputable def hardCorePaperRadius (Delta : ℝ) : ℝ :=
  2 / (1 + hardCorePaperRatio Delta)

theorem hardCorePaperRatio_nonneg {Delta : ℝ} (hDelta0 : 0 ≤ Delta) :
    0 ≤ hardCorePaperRatio Delta := by
  unfold hardCorePaperRatio
  positivity

theorem hardCorePaperRadius_pos {Delta : ℝ} (hDelta0 : 0 ≤ Delta) :
    0 < hardCorePaperRadius Delta := by
  unfold hardCorePaperRadius
  have hq0 := hardCorePaperRatio_nonneg hDelta0
  positivity

theorem one_lt_hardCorePaperRadius {Delta : ℝ} (hDelta0 : 0 ≤ Delta)
    (hq : hardCorePaperRatio Delta < 1) :
    1 < hardCorePaperRadius Delta := by
  have hq0 := hardCorePaperRatio_nonneg hDelta0
  unfold hardCorePaperRadius
  apply (lt_div_iff₀ (by positivity : 0 < 1 + hardCorePaperRatio Delta)).2
  nlinarith

theorem hardCorePaperRatio_mul_radius_lt_one {Delta : ℝ}
    (hDelta0 : 0 ≤ Delta) (hq : hardCorePaperRatio Delta < 1) :
    hardCorePaperRatio Delta * hardCorePaperRadius Delta < 1 := by
  have hq0 := hardCorePaperRatio_nonneg hDelta0
  unfold hardCorePaperRadius
  rw [show hardCorePaperRatio Delta * (2 / (1 + hardCorePaperRatio Delta)) =
      (2 * hardCorePaperRatio Delta) / (1 + hardCorePaperRatio Delta) by ring]
  apply (div_lt_iff₀ (by positivity : 0 < 1 + hardCorePaperRatio Delta)).2
  nlinarith

omit [Fintype alpha] in
/-- A bottom incompatibility graph forces an ordered tuple to be injective
when incompatibility is reflexive. -/
theorem injective_of_tupleRelationGraph_eq_bot
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    {V : Type*} [Fintype V] [DecidableEq V] (x : V → alpha)
    (hx : tupleRelationGraph R hR x = ⊥) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have hadj : (tupleRelationGraph R hR x).Adj i j := by
    rw [tupleRelationGraph_adj]
    constructor
    · exact hne
    · rw [hij]
      exact hrefl _
  rw [hx] at hadj
  exact hadj

/-- Reflexivity makes the ordered hard-core moment vanish above the number
of available polymers. -/
theorem hardCoreMoment_eq_zero_of_card_lt
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {r : ℕ} (hr : Fintype.card alpha < r) :
    hardCoreMoment R hR w r = 0 := by
  classical
  unfold hardCoreMoment
  apply Finset.sum_eq_zero
  intro x _hx
  have hgraph : tupleRelationGraph R hR x ≠ ⊥ := by
    intro hxbot
    have hinj := injective_of_tupleRelationGraph_eq_bot R hR hrefl x hxbot
    have hcard := Fintype.card_le_of_injective x hinj
    have : r ≤ Fintype.card alpha := by simpa using hcard
    exact (not_le_of_gt hr) this
  rw [if_neg hgraph]

theorem hardCoreMomentCoefficient_eq_zero_of_card_lt
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {r : ℕ} (hr : Fintype.card alpha < r) :
    hardCoreMomentCoefficient R hR w r = 0 := by
  unfold hardCoreMomentCoefficient
  rw [hardCoreMoment_eq_zero_of_card_lt R hR hrefl w hr, zero_div]

/-- The finite ordered-tuple presentation of the hard-core partition
function.  Reflexivity makes this the usual sum over compatible subsets:
each compatible subset of size `r` has exactly `r!` orderings. -/
noncomputable def hardCorePartitionFunction
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (Fintype.card alpha + 1),
    hardCoreMomentCoefficient R hR w r

/-- The moment generating series at a scalar activity parameter. -/
noncomputable def genericHardCoreMomentSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    (x : ℝ) : ℝ :=
  ∑' r : ℕ, hardCoreMomentCoefficient R hR w r * x ^ r

/-- The connected cluster series, with degree zero omitted. -/
noncomputable def genericHardCoreClusterSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    (x : ℝ) : ℝ :=
  ∑' k : ℕ, hardCoreClusterCoefficient R hR w (k + 1) * x ^ (k + 1)

/-- Termwise derivative of the connected cluster series. -/
noncomputable def genericHardCoreClusterDerivativeSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    (x : ℝ) : ℝ :=
  ∑' k : ℕ,
    (hardCoreClusterCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * x ^ k

/-- Termwise derivative of the finite moment series. -/
noncomputable def genericHardCoreMomentDerivativeSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    (x : ℝ) : ℝ :=
  ∑' r : ℕ,
    (hardCoreMomentCoefficient R hR w r * (r : ℝ)) * x ^ (r - 1)

theorem hardCoreMomentCoefficient_zero
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ) :
    hardCoreMomentCoefficient R hR w 0 = 1 := by
  classical
  have hall (x : Fin 0 → alpha) : tupleRelationGraph R hR x = ⊥ := by
    apply SimpleGraph.ext
    funext i j
    exact Fin.elim0 i
  simp [hardCoreMomentCoefficient, hardCoreMoment, hall]

theorem genericHardCoreMomentSeries_zero
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ) :
    genericHardCoreMomentSeries R hR w 0 = 1 := by
  unfold genericHardCoreMomentSeries
  rw [tsum_eq_sum (s := {0})]
  · simp [hardCoreMomentCoefficient_zero]
  · intro r hr
    have hr0 : r ≠ 0 := by simpa using hr
    simp [zero_pow hr0]

theorem genericHardCoreClusterSeries_zero
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ) :
    genericHardCoreClusterSeries R hR w 0 = 0 := by
  unfold genericHardCoreClusterSeries
  simp

/-- The finite moment series at one is the hard-core partition function. -/
theorem genericHardCoreMomentSeries_one_eq_partition
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) :
    genericHardCoreMomentSeries R hR w 1 =
      hardCorePartitionFunction R hR w := by
  unfold genericHardCoreMomentSeries hardCorePartitionFunction
  rw [tsum_eq_sum (s := Finset.range (Fintype.card alpha + 1))]
  · simp
  · intro r hr
    have hcard : Fintype.card alpha < r := by
      have : Fintype.card alpha + 1 ≤ r := by
        simpa only [Finset.mem_range, not_lt] using hr
      omega
    rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
      zero_mul]

/-- The signed connected coefficient is dominated by the unsigned absolute
cluster term. -/
theorem abs_hardCoreClusterCoefficient_le_absoluteClusterTerm
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    (r : ℕ) :
    |hardCoreClusterCoefficient R hR w r| ≤
      absoluteClusterTerm R hR (fun p ↦ |w p|) r := by
  classical
  let F : (Fin r → alpha) → ℝ := fun x ↦
    (((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)) *
      ∏ i, w (x i)
  have hsum : |∑ x : Fin r → alpha, F x| ≤
      ∑ x : Fin r → alpha,
        |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
          ∏ i, |w (x i)| := by
    calc
      |∑ x : Fin r → alpha, F x| ≤ ∑ x : Fin r → alpha, |F x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _hx
        unfold F
        rw [abs_mul, Finset.abs_prod]
  unfold hardCoreClusterCoefficient connectedActivity connectedActivityOnType
  unfold absoluteClusterTerm
  have hfac : 0 < (r.factorial : ℝ) := by positivity
  calc
    |(∑ x : Fin r → alpha,
        (((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)) *
          ∏ i, w (x i)) / (r.factorial : ℝ)| =
        (1 / (r.factorial : ℝ)) * |∑ x : Fin r → alpha, F x| := by
      rw [abs_div, abs_of_pos hfac]
      dsimp only [F]
      ring
    _ ≤ (1 / (r.factorial : ℝ)) *
        ∑ x : Fin r → alpha,
          |((ursellCoefficient (tupleRelationGraph R hR x) : ℤ) : ℝ)| *
            ∏ i, |w (x i)| :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Absolute summability of the signed connected series under the exact
paper hypothesis. -/
theorem summable_hardCoreClusterCoefficient_paper
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ y, relationNeighbourActivity R (fun p ↦ |w p|) y ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : Real.exp 1 * Delta < 1) :
    Summable (fun k : ℕ ↦ hardCoreClusterCoefficient R hR w (k + 1)) := by
  have habs := summable_absoluteClusterTerm_paper R hR (fun p ↦ |w p|)
    (W := W) (Δ := Delta) (fun p ↦ abs_nonneg (w p)) hW hDelta hDelta0 hq
  apply habs.of_norm_bounded
  intro k
  simpa only [Real.norm_eq_abs] using
    abs_hardCoreClusterCoefficient_le_absoluteClusterTerm R hR w (k + 1)

private theorem summable_succ_mul_pow_of_ratio_lt_one {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k + 1 : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hlinear : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) :=
    summable_geometric_of_norm_lt_one hnorm
  convert hlinear.add hgeom using 1
  ext k
  ring

theorem norm_genericHardCoreClusterDerivativeTerm_le
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    {W Delta y : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta)
    (hy : y ∈ Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta))
    (k : ℕ) :
    ‖(hardCoreClusterCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * y ^ k‖ ≤
      (2 * W) * ((k + 1 : ℝ) *
        (hardCorePaperRatio Delta * hardCorePaperRadius Delta) ^ k) := by
  have hW0 : 0 ≤ W :=
    (Finset.sum_nonneg fun p _ ↦ abs_nonneg (w p)).trans hW
  have hq0 := hardCorePaperRatio_nonneg hDelta0
  have hc0 := (hardCorePaperRadius_pos hDelta0).le
  have habs := abs_hardCoreClusterCoefficient_le_absoluteClusterTerm
    R hR w (k + 1)
  have hcluster := absoluteClusterTerm_le_paper_geometric
    R hR (fun p ↦ |w p|) (W := W) (Δ := Delta)
    (fun p ↦ abs_nonneg (w p)) hW hDelta hDelta0
    (show 1 ≤ k + 1 by omega)
  have hb : |hardCoreClusterCoefficient R hR w (k + 1)| ≤
      2 * W * (hardCorePaperRatio Delta) ^ k := by
    exact habs.trans (by
      simpa only [Nat.add_sub_cancel, hardCorePaperRatio] using hcluster)
  have hyabs : |y| ≤ hardCorePaperRadius Delta :=
    le_of_lt (abs_lt.mpr hy)
  have hk0 : 0 ≤ (k + 1 : ℝ) := by positivity
  calc
    ‖(hardCoreClusterCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * y ^ k‖ =
        |hardCoreClusterCoefficient R hR w (k + 1)| *
          (k + 1 : ℝ) * |y| ^ k := by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      rw [abs_of_nonneg hk0]
    _ ≤ (2 * W * hardCorePaperRatio Delta ^ k) *
        (k + 1 : ℝ) * hardCorePaperRadius Delta ^ k := by
      gcongr
    _ = (2 * W) * ((k + 1 : ℝ) *
        (hardCorePaperRatio Delta * hardCorePaperRadius Delta) ^ k) := by
      rw [mul_pow]
      ring

set_option maxHeartbeats 800000 in
theorem hasDerivAt_genericHardCoreClusterSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (w : alpha → ℝ)
    {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : hardCorePaperRatio Delta < 1)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta)) :
    HasDerivAt (genericHardCoreClusterSeries R hR w)
      (genericHardCoreClusterDerivativeSeries R hR w x) x := by
  let q : ℝ := hardCorePaperRatio Delta * hardCorePaperRadius Delta
  let u : ℕ → ℝ := fun k ↦ (2 * W) * ((k + 1 : ℝ) * q ^ k)
  let f : ℕ → ℝ → ℝ := fun k y ↦
    hardCoreClusterCoefficient R hR w (k + 1) * y ^ (k + 1)
  let f' : ℕ → ℝ → ℝ := fun k y ↦
    (hardCoreClusterCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * y ^ k
  have hq0 : 0 ≤ q := mul_nonneg (hardCorePaperRatio_nonneg hDelta0)
    (hardCorePaperRadius_pos hDelta0).le
  have hq1 : q < 1 := by
    simpa only [q] using hardCorePaperRatio_mul_radius_lt_one hDelta0 hq
  have hu : Summable u :=
    (summable_succ_mul_pow_of_ratio_lt_one hq0 hq1).mul_left (2 * W)
  have hzero : Summable (fun k : ℕ ↦ f k 0) := by
    dsimp only [f]
    simpa using (summable_zero : Summable (fun _k : ℕ ↦ (0 : ℝ)))
  have hf (k : ℕ) (y : ℝ) : HasDerivAt (f k) (f' k y) y := by
    dsimp only [f, f']
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_assoc] using
      ((hasDerivAt_pow (k + 1) y).const_mul
        (hardCoreClusterCoefficient R hR w (k + 1)))
  have hraw : HasDerivAt (fun y ↦ ∑' k, f k y) (∑' k, f' k x) x :=
    hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
      (t := Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta))
      (y₀ := (0 : ℝ)) hu isOpen_Ioo isPreconnected_Ioo
      (fun k y _hy ↦ hf k y)
      (fun k y hy ↦ by
        dsimp only [f', u, q]
        exact norm_genericHardCoreClusterDerivativeTerm_le
          R hR w hW hDelta hDelta0 hy k)
      (by constructor <;> nlinarith [hardCorePaperRadius_pos hDelta0])
      hzero hx
  simpa only [genericHardCoreClusterSeries,
    genericHardCoreClusterDerivativeSeries, f, f'] using hraw

private theorem summable_genericHardCoreMomentTerm
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) (x : ℝ) :
    Summable (fun r : ℕ ↦ hardCoreMomentCoefficient R hR w r * x ^ r) := by
  apply summable_of_ne_finset_zero
    (s := Finset.range (Fintype.card alpha + 1))
  intro r hr
  have hcard : Fintype.card alpha < r := by
    have : Fintype.card alpha + 1 ≤ r := by
      simpa only [Finset.mem_range, not_lt] using hr
    omega
  rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
    zero_mul]

theorem hasDerivAt_genericHardCoreMomentSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) (x : ℝ) :
    HasDerivAt (genericHardCoreMomentSeries R hR w)
      (genericHardCoreMomentDerivativeSeries R hR w x) x := by
  have hfun : genericHardCoreMomentSeries R hR w = fun y : ℝ ↦
      ∑ r ∈ Finset.range (Fintype.card alpha + 1),
        hardCoreMomentCoefficient R hR w r * y ^ r := by
    funext y
    unfold genericHardCoreMomentSeries
    rw [tsum_eq_sum (s := Finset.range (Fintype.card alpha + 1))]
    intro r hr
    have hcard : Fintype.card alpha < r := by
      have : Fintype.card alpha + 1 ≤ r := by
        simpa only [Finset.mem_range, not_lt] using hr
      omega
    rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
      zero_mul]
  rw [hfun]
  have hfinite := HasDerivAt.fun_sum
    (u := Finset.range (Fintype.card alpha + 1))
    (fun r _hr ↦ (hasDerivAt_pow r x).const_mul
      (hardCoreMomentCoefficient R hR w r))
  convert hfinite using 1
  unfold genericHardCoreMomentDerivativeSeries
  rw [tsum_eq_sum (s := Finset.range (Fintype.card alpha + 1))]
  · apply Finset.sum_congr rfl
    intro r _hr
    ring
  · intro r hr
    have hcard : Fintype.card alpha < r := by
      have : Fintype.card alpha + 1 ≤ r := by
        simpa only [Finset.mem_range, not_lt] using hr
      omega
    rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
      zero_mul, zero_mul]

private theorem genericHardCoreMomentDerivativeSeries_eq_shift
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) (x : ℝ) :
    genericHardCoreMomentDerivativeSeries R hR w x =
      ∑' k : ℕ,
        (hardCoreMomentCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * x ^ k := by
  unfold genericHardCoreMomentDerivativeSeries
  let N := Fintype.card alpha
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · rw [tsum_eq_sum (s := Finset.range N)]
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, add_zero]
    · intro k hk
      have hcard : Fintype.card alpha < k + 1 := by
        have : N ≤ k := by
          simpa only [Finset.mem_range, not_lt] using hk
        simpa only [N] using Nat.lt_succ_of_le this
      rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
        zero_mul, zero_mul]
  · intro r hr
    have hcard : Fintype.card alpha < r := by
      have : N + 1 ≤ r := by
        simpa only [Finset.mem_range, not_lt] using hr
      simpa only [N] using Nat.lt_of_succ_le this
    rw [hardCoreMomentCoefficient_eq_zero_of_card_lt R hR hrefl w hcard,
      zero_mul, zero_mul]

/-- The analytic moment series satisfies the formal equation `A' = B' A`. -/
theorem genericHardCoreMomentSeries_ode
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : hardCorePaperRatio Delta < 1)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta)) :
    genericHardCoreMomentDerivativeSeries R hR w x =
      genericHardCoreClusterDerivativeSeries R hR w x *
        genericHardCoreMomentSeries R hR w x := by
  rw [genericHardCoreMomentDerivativeSeries_eq_shift R hR hrefl w]
  unfold genericHardCoreClusterDerivativeSeries genericHardCoreMomentSeries
  have hd : Summable (fun k : ℕ ↦
      ‖(hardCoreClusterCoefficient R hR w (k + 1) * (k + 1 : ℝ)) * x ^ k‖) := by
    let q := hardCorePaperRatio Delta * hardCorePaperRadius Delta
    have hq0 : 0 ≤ q := mul_nonneg (hardCorePaperRatio_nonneg hDelta0)
      (hardCorePaperRadius_pos hDelta0).le
    have hq1 : q < 1 := by
      simpa only [q] using hardCorePaperRatio_mul_radius_lt_one hDelta0 hq
    have hu : Summable (fun k : ℕ ↦
        (2 * W) * ((k + 1 : ℝ) * q ^ k)) :=
      (summable_succ_mul_pow_of_ratio_lt_one hq0 hq1).mul_left (2 * W)
    apply hu.of_norm_bounded
    intro k
    simpa only [Real.norm_eq_abs, abs_abs, q] using
      (norm_genericHardCoreClusterDerivativeTerm_le (alpha := alpha)
        R hR w hW hDelta hDelta0 hx k)
  have ha := (summable_genericHardCoreMomentTerm R hR hrefl w x).norm
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hd ha]
  symm
  apply tsum_congr
  intro m
  have hrec := hardCore_isMomentCumulantRecurrence R hR w m
  calc
    ∑ ij ∈ Finset.antidiagonal m,
        ((hardCoreClusterCoefficient R hR w (ij.1 + 1) * (ij.1 + 1 : ℝ)) *
          x ^ ij.1) *
          (hardCoreMomentCoefficient R hR w ij.2 * x ^ ij.2) =
      (∑ ij ∈ Finset.antidiagonal m,
        (hardCoreClusterCoefficient R hR w (ij.1 + 1) * (ij.1 + 1 : ℝ)) *
          hardCoreMomentCoefficient R hR w ij.2) * x ^ m := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hadd : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
      rw [← hadd, pow_add]
      ring
    _ = (hardCoreMomentCoefficient R hR w (m + 1) * (m + 1 : ℝ)) *
        x ^ m := by rw [← hrec]

/-- Generic analytic exponential formula on an interval containing unit
activity, under exactly `e Δ < 1`. -/
theorem genericHardCoreMomentSeries_eq_exp_clusterSeries
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : hardCorePaperRatio Delta < 1)
    {x : ℝ}
    (hx : x ∈ Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta)) :
    genericHardCoreMomentSeries R hR w x =
      Real.exp (genericHardCoreClusterSeries R hR w x) := by
  let A : ℝ → ℝ := genericHardCoreMomentSeries R hR w
  let H : ℝ → ℝ := fun y ↦
    A y * Real.exp (-genericHardCoreClusterSeries R hR w y)
  have hH (y : ℝ)
      (hy : y ∈ Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta)) :
      HasDerivAt H 0 y := by
    have hA := hasDerivAt_genericHardCoreMomentSeries R hR hrefl w y
    have hB := hasDerivAt_genericHardCoreClusterSeries
      R hR w hW hDelta hDelta0 hq hy
    have hprod := hA.mul hB.neg.exp
    convert hprod using 1
    rw [genericHardCoreMomentSeries_ode
      R hR hrefl w hW hDelta hDelta0 hq hy]
    ring
  have hzeroMem : (0 : ℝ) ∈
      Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta) := by
    constructor <;> nlinarith [hardCorePaperRadius_pos hDelta0]
  have hconst : H x = H 0 := by
    apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    · intro y hy
      exact (hH y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      exact (hH y hy).deriv
    · exact hx
    · exact hzeroMem
  have hunit : genericHardCoreMomentSeries R hR w x *
      Real.exp (-genericHardCoreClusterSeries R hR w x) = 1 := by
    simpa only [H, A, genericHardCoreMomentSeries_zero,
      genericHardCoreClusterSeries_zero, neg_zero, Real.exp_zero, mul_one]
      using hconst
  calc
    genericHardCoreMomentSeries R hR w x =
        genericHardCoreMomentSeries R hR w x *
          (Real.exp (-genericHardCoreClusterSeries R hR w x) *
            Real.exp (genericHardCoreClusterSeries R hR w x)) := by
      rw [← Real.exp_add]
      simp
    _ = (genericHardCoreMomentSeries R hR w x *
        Real.exp (-genericHardCoreClusterSeries R hR w x)) *
          Real.exp (genericHardCoreClusterSeries R hR w x) := by ring
    _ = Real.exp (genericHardCoreClusterSeries R hR w x) := by
      rw [hunit, one_mul]

/-- The finite hard-core partition function is the exponential of the
absolutely convergent connected series. -/
theorem hardCorePartitionFunction_eq_exp_cluster
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : Real.exp 1 * Delta < 1) :
    hardCorePartitionFunction R hR w =
      Real.exp (∑' k : ℕ, hardCoreClusterCoefficient R hR w (k + 1)) := by
  have hq' : hardCorePaperRatio Delta < 1 := by
    simpa only [hardCorePaperRatio] using hq
  have hrad := one_lt_hardCorePaperRadius hDelta0 hq'
  have hone : (1 : ℝ) ∈
      Set.Ioo (-hardCorePaperRadius Delta) (hardCorePaperRadius Delta) := by
    constructor
    · nlinarith [hardCorePaperRadius_pos hDelta0]
    · exact hrad
  have hexp := genericHardCoreMomentSeries_eq_exp_clusterSeries
    R hR hrefl w hW hDelta hDelta0 hq' hone
  rw [genericHardCoreMomentSeries_one_eq_partition R hR hrefl w] at hexp
  simpa [genericHardCoreClusterSeries] using hexp

theorem hardCorePartitionFunction_pos
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : Real.exp 1 * Delta < 1) :
    0 < hardCorePartitionFunction R hR w := by
  rw [hardCorePartitionFunction_eq_exp_cluster
    R hR hrefl w hW hDelta hDelta0 hq]
  exact Real.exp_pos _

/-- The paper's generic absolute-cluster logarithm identity. -/
theorem log_hardCorePartitionFunction_eq_cluster
    (R : alpha → alpha → Prop) (hR : Symmetric R) (hrefl : Reflexive R)
    (w : alpha → ℝ) {W Delta : ℝ} (hW : ∑ p, |w p| ≤ W)
    (hDelta : ∀ p, relationNeighbourActivity R (fun x ↦ |w x|) p ≤ Delta)
    (hDelta0 : 0 ≤ Delta) (hq : Real.exp 1 * Delta < 1) :
    Real.log (hardCorePartitionFunction R hR w) =
      ∑' k : ℕ, hardCoreClusterCoefficient R hR w (k + 1) := by
  rw [hardCorePartitionFunction_eq_exp_cluster
    R hR hrefl w hW hDelta hDelta0 hq, Real.log_exp]

end LatinRectangles
