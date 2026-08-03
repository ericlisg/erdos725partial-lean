import LatinRectangles.GammaTail
import LatinRectangles.PermanentDeterminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform determinant-potential bounds on the upper Gamma event

This file turns the generic spectral estimates for the determinant potential
into the explicit half-line bounds used in the Gamma-averaging argument.  The
eventual smallness hypothesis of the paper is represented by the convenient
finite inequality `4 * s ≤ n`.
-/

open Set
open MeasureTheory

namespace LatinRectangles

/-- On the upper Gamma event, the determinant potential is nonnegative and
of order `C₀ s / n`. -/
theorem permanentDeterminantPotential_upperEvent_bounds {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (ht : (n : ℝ) / 2 ≤ t) :
    0 ≤ permanentDeterminantPotential E t ∧
      permanentDeterminantPotential E t ≤ 4 * C₀ * s / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hst : 2 * s ≤ t := by
    have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
    linarith
  have hsquare : s ^ 2 / t ^ 2 ≤ (1 / 4 : ℝ) := by
    have hsle : s ≤ t / 2 := by linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    apply (div_le_iff₀ ht2).2
    nlinarith
  have hbase := permanentDeterminantPotential_nonneg_and_le h hs hC₀ ht0
    hsquare (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have ht2 : ((n : ℝ) / 2) ^ 2 ≤ t ^ 2 := by
    gcongr
  have hden : 0 < 2 * t ^ 2 * (1 - (1 / 4 : ℝ)) := by positivity
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  rw [div_le_iff₀ hden]
  field_simp [hnne]
  nlinarith [mul_nonneg hC₀ (mul_nonneg hnR.le hs)]

/-- Explicit first-derivative bound on `[n/2,∞)`. -/
theorem abs_permanentEigenPotentialDeriv_upperEvent_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (ht : (n : ℝ) / 2 ≤ t) :
    |permanentEigenPotentialDeriv E t| ≤ 16 * C₀ * s / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hst : 2 * s ≤ t := by
    have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
    linarith
  have hbase := abs_permanentEigenPotentialDeriv_le h hs hC₀ ht0 hst
  calc
    |permanentEigenPotentialDeriv E t| ≤
        2 * C₀ * (n : ℝ) * s / t ^ 3 := hbase
    _ ≤ 16 * C₀ * s / (n : ℝ) ^ 2 := by
      have ht3 : ((n : ℝ) / 2) ^ 3 ≤ t ^ 3 := by gcongr
      have htnonneg : 0 ≤ 2 * C₀ * (n : ℝ) * s := by positivity
      have hden0 : 0 < t ^ 3 := pow_pos ht0 3
      have hnne : (n : ℝ) ≠ 0 := hnR.ne'
      rw [div_le_iff₀ hden0]
      field_simp [hnne]
      nlinarith

/-- Explicit second-derivative bound on `[n/2,∞)`. -/
theorem abs_permanentEigenPotentialSecondDeriv_upperEvent_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (ht : (n : ℝ) / 2 ≤ t) :
    |permanentEigenPotentialSecondDeriv E t| ≤
      192 * C₀ * s / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hst : 2 * s ≤ t := by
    have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
    linarith
  have hbase := abs_permanentEigenPotentialSecondDeriv_le h hs hC₀ ht0 hst
  calc
    |permanentEigenPotentialSecondDeriv E t| ≤
        12 * C₀ * (n : ℝ) * s / t ^ 4 := hbase
    _ ≤ 192 * C₀ * s / (n : ℝ) ^ 3 := by
      have ht4 : ((n : ℝ) / 2) ^ 4 ≤ t ^ 4 := by gcongr
      have hden0 : 0 < t ^ 4 := pow_pos ht0 4
      have hnne : (n : ℝ) ≠ 0 := hnR.ne'
      rw [div_le_iff₀ hden0]
      field_simp [hnne]
      nlinarith [mul_nonneg hC₀ hs]

/-- A two-derivative mean-value estimate, stated in a form that avoids any
choice of an intermediate point. -/
theorem abs_secondOrderRemainder_le {f f' f'' : ℝ → ℝ}
    {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |f b - f a - f' a * (b - a)| ≤ M * (b - a) ^ 2 := by
  have hM0 : 0 ≤ M := by
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    exact (abs_nonneg (f'' a)).trans (hM a ha)
  have hdiff : ∀ x ∈ Set.Icc a b, |f' x - f' a| ≤ M * (b - a) := by
    intro x hx
    have hraw := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := a) (b := b) (f := f') (f' := f'')
      (fun y hy ↦ (hf' y hy).hasDerivWithinAt)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y (Set.Ico_subset_Icc_self hy))
      x hx
    rw [Real.norm_eq_abs] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hM0)
  let g : ℝ → ℝ := fun x ↦ f x - f a - f' a * (x - a)
  have hg : ∀ x ∈ Set.Icc a b,
      HasDerivAt g (f' x - f' a) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ ↦ f' a * (y - a)) (f' a) x := by
      convert (hasDerivAt_const x (f' a)).mul
        ((hasDerivAt_id x).sub (hasDerivAt_const x a)) using 1
      all_goals ring
    simpa only [g] using ((hf x hx).sub_const (f a)).sub hlin
  have hraw := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := a) (b := b) (f := g) (f' := fun x ↦ f' x - f' a)
    (fun x hx ↦ (hg x hx).hasDerivWithinAt)
    (fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hdiff x (Set.Ico_subset_Icc_self hx))
    b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs] at hraw
  have hga : g a = 0 := by simp [g]
  have hgb : g b = f b - f a - f' a * (b - a) := by rfl
  rw [hga, sub_zero, hgb] at hraw
  nlinarith [sq_nonneg (b - a)]

/-- The determinant potential admits the required uniform linearization
about `n` throughout the upper Gamma event.  The factor `384` covers both
sides of the expansion point; on the right side the sharper factor is `192`.
-/
theorem permanentEigenPotential_upperEvent_taylor {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (ht : (n : ℝ) / 2 ≤ t) :
    |permanentEigenPotential E t - permanentEigenPotential E n -
        permanentEigenPotentialDeriv E n * (t - n)| ≤
      (384 * C₀ * s / (n : ℝ) ^ 3) * (t - n) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let M : ℝ := 192 * C₀ * s / (n : ℝ) ^ 3
  have hM0 : 0 ≤ M := by positivity
  have hgap : ∀ x : ℝ, (n : ℝ) / 2 ≤ x →
      ∀ i : Fin n, 1 - permanentGramEigenvalue E i / x ^ 2 ≠ 0 := by
    intro x hx i
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx
    have hsx : 2 * s ≤ x := by
      have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
      linarith
    have hlam := permanentGramEigenvalue_le h hs i
    have hs2 : s ^ 2 ≤ x ^ 2 / 4 := by
      have : s ≤ x / 2 := by linarith
      nlinarith
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
    have : permanentGramEigenvalue E i / x ^ 2 ≤ 1 / 4 := by
      apply (div_le_iff₀ hx2).2
      nlinarith
    linarith
  have hD : ∀ x : ℝ, (n : ℝ) / 2 ≤ x →
      HasDerivAt (permanentEigenPotential E)
        (permanentEigenPotentialDeriv E x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le
      (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx).ne'
    exact hasDerivAt_permanentEigenPotential E hx0 (hgap x hx)
  have hD' : ∀ x : ℝ, (n : ℝ) / 2 ≤ x →
      HasDerivAt (permanentEigenPotentialDeriv E)
        (permanentEigenPotentialSecondDeriv E x) x := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le
      (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx).ne'
    exact hasDerivAt_permanentEigenPotentialDeriv E hx0 (hgap x hx)
  have hD'' : ∀ x : ℝ, (n : ℝ) / 2 ≤ x →
      |permanentEigenPotentialSecondDeriv E x| ≤ M := by
    intro x hx
    exact abs_permanentEigenPotentialSecondDeriv_upperEvent_le
      hn h hs hC₀ hsmall hx
  by_cases hnt : (n : ℝ) ≤ t
  · have hforward := abs_secondOrderRemainder_le (a := (n : ℝ))
      (b := t) (M := M) hnt
      (fun x hx ↦ hD x (le_trans (by linarith : (n : ℝ) / 2 ≤ n) hx.1))
      (fun x hx ↦ hD' x (le_trans (by linarith : (n : ℝ) / 2 ≤ n) hx.1))
      (fun x hx ↦ hD'' x (le_trans (by linarith : (n : ℝ) / 2 ≤ n) hx.1))
    exact hforward.trans (by
      have hsq : 0 ≤ (t - (n : ℝ)) ^ 2 := sq_nonneg _
      rw [show 384 * C₀ * s / (n : ℝ) ^ 3 = 2 * M by
        dsimp only [M]
        ring]
      nlinarith [mul_nonneg hM0 hsq])
  · have htn : t ≤ (n : ℝ) := le_of_not_ge hnt
    have hforward := abs_secondOrderRemainder_le (a := t) (b := (n : ℝ))
      (M := M) htn
      (fun x hx ↦ hD x (ht.trans hx.1))
      (fun x hx ↦ hD' x (ht.trans hx.1))
      (fun x hx ↦ hD'' x (ht.trans hx.1))
    have hderiv := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := t) (b := (n : ℝ))
      (f := permanentEigenPotentialDeriv E)
      (f' := permanentEigenPotentialSecondDeriv E)
      (fun x hx ↦ (hD' x (ht.trans hx.1)).hasDerivWithinAt)
      (fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hD'' x (ht.trans (Set.Ico_subset_Icc_self hx).1))
      (n : ℝ) ⟨htn, le_rfl⟩
    rw [Real.norm_eq_abs] at hderiv
    calc
      |permanentEigenPotential E t - permanentEigenPotential E n -
          permanentEigenPotentialDeriv E n * (t - n)| =
        |-(permanentEigenPotential E n - permanentEigenPotential E t -
            permanentEigenPotentialDeriv E t * (n - t)) +
          (permanentEigenPotentialDeriv E n -
            permanentEigenPotentialDeriv E t) * (n - t)| := by
          congr 1
          ring
      _ ≤ |permanentEigenPotential E n - permanentEigenPotential E t -
            permanentEigenPotentialDeriv E t * (n - t)| +
          |permanentEigenPotentialDeriv E n -
            permanentEigenPotentialDeriv E t| * |n - t| := by
          simpa only [abs_mul, abs_neg, abs_sub_comm] using abs_add_le
            (-(permanentEigenPotential E n - permanentEigenPotential E t -
              permanentEigenPotentialDeriv E t * (n - t)))
            ((permanentEigenPotentialDeriv E n -
              permanentEigenPotentialDeriv E t) * (n - t))
      _ ≤ M * (n - t) ^ 2 + (M * (n - t)) * (n - t) := by
          have hdelta : 0 ≤ (n : ℝ) - t := sub_nonneg.mpr htn
          rw [abs_of_nonneg hdelta]
          exact add_le_add hforward (mul_le_mul_of_nonneg_right hderiv hdelta)
      _ = (384 * C₀ * s / (n : ℝ) ^ 3) * (t - n) ^ 2 := by
          dsimp only [M]
          ring

/-! ## Restricted Gamma expectations and their exact decomposition -/

/-- Gamma expectation restricted to the event `T ≥ n/2`. -/
noncomputable def gammaUpperTailExpectation (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∫ t : ℝ in Set.Ici ((n : ℝ) / 2),
      Real.exp (-t) * t ^ n * f t

/-- Splitting the explicit Gamma integral at `n/2` is exact. -/
theorem gammaExpectation_eq_lower_add_upper {n : ℕ} (hn : 1 ≤ n)
    (f : ℝ → ℝ)
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t) (Set.Ioi 0)) :
    gammaExpectation n f =
      gammaLowerTailExpectation n f + gammaUpperTailExpectation n f := by
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    positivity
  have hlow := hf.mono_set (Set.Ioo_subset_Ioi_self :
    Set.Ioo (0 : ℝ) ((n : ℝ) / 2) ⊆ Set.Ioi 0)
  have hupp : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t)
      (Set.Ici ((n : ℝ) / 2)) := by
    apply hf.mono_set
    intro t ht
    exact lt_of_lt_of_le ha ht
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) ((n : ℝ) / 2))
      (Set.Ici ((n : ℝ) / 2)) :=
    (Set.Iio_disjoint_Ici (a := (n : ℝ) / 2)
      (b := (n : ℝ) / 2) le_rfl).mono Set.Ioo_subset_Iio_self Subset.rfl
  rw [gammaExpectation, gammaLowerTailExpectation, gammaUpperTailExpectation,
    ← Set.Ioo_union_Ici_eq_Ioi ha,
    setIntegral_union hdisj measurableSet_Ici hlow hupp]
  ring

theorem gammaWeightedSubN_integrableOn (n : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n)) (Set.Ioi 0) := by
  have h1 := gammaWeightedPowMul_integrableOn n 1 1
  have h0 := gammaWeightedPowMul_integrableOn n 0 (-(n : ℝ))
  have hadd := h1.add h0
  refine hadd.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp only [Pi.add_apply, pow_one, mul_one, pow_zero]
  ring

theorem gammaWeightedSubNSq_integrableOn (n : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n) ^ 2)
      (Set.Ioi 0) := by
  have h2 := gammaWeightedPowMul_integrableOn n 2 1
  have h1 := gammaWeightedPowMul_integrableOn n 1 (-2 * (n : ℝ))
  have h0 := gammaWeightedPowMul_integrableOn n 0 ((n : ℝ) ^ 2)
  have hadd := (h2.add h1).add h0
  refine hadd.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp only [Pi.add_apply, pow_one, mul_one, pow_zero]
  ring

theorem gammaWeightedSubNFourth_integrableOn (n : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n) ^ 4)
      (Set.Ioi 0) := by
  let f4 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n * (t ^ 4 * 1)
  let f3 : ℝ → ℝ := fun t ↦
    Real.exp (-t) * t ^ n * (t ^ 3 * (-4 * (n : ℝ)))
  let f2 : ℝ → ℝ := fun t ↦
    Real.exp (-t) * t ^ n * (t ^ 2 * (6 * (n : ℝ) ^ 2))
  let f1 : ℝ → ℝ := fun t ↦
    Real.exp (-t) * t ^ n * (t ^ 1 * (-4 * (n : ℝ) ^ 3))
  let f0 : ℝ → ℝ := fun t ↦
    Real.exp (-t) * t ^ n * (t ^ 0 * (n : ℝ) ^ 4)
  have h4 : IntegrableOn f4 (Set.Ioi 0) := gammaWeightedPowMul_integrableOn n 4 1
  have h3 : IntegrableOn f3 (Set.Ioi 0) :=
    gammaWeightedPowMul_integrableOn n 3 (-4 * (n : ℝ))
  have h2 : IntegrableOn f2 (Set.Ioi 0) :=
    gammaWeightedPowMul_integrableOn n 2 (6 * (n : ℝ) ^ 2)
  have h1 : IntegrableOn f1 (Set.Ioi 0) :=
    gammaWeightedPowMul_integrableOn n 1 (-4 * (n : ℝ) ^ 3)
  have h0 : IntegrableOn f0 (Set.Ioi 0) :=
    gammaWeightedPowMul_integrableOn n 0 ((n : ℝ) ^ 4)
  have hadd := (((h4.add h3).add h2).add h1).add h0
  refine hadd.congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  simp only [Pi.add_apply, f4, f3, f2, f1, f0, pow_one, mul_one, pow_zero]
  ring

/-- The upper event has mass exactly one minus the lower-event mass. -/
theorem gammaUpperTailExpectation_one {n : ℕ} (hn : 1 ≤ n) :
    gammaUpperTailExpectation n (fun _ ↦ 1) = 1 - gammaLowerTailMass n := by
  have hsplit := gammaExpectation_eq_lower_add_upper hn (fun _ : ℝ ↦ 1)
    (by simpa using gammaWeightedPow_integrableOn n 0)
  rw [gammaExpectation_one] at hsplit
  change 1 = gammaLowerTailMass n +
    gammaUpperTailExpectation n (fun _ : ℝ ↦ 1) at hsplit
  linarith

/-- The omitted first centered moment is bounded by `n` times the lower
Gamma mass. -/
theorem abs_gammaLowerTailExpectation_sub_n_le {n : ℕ} (hn : 1 ≤ n) :
    |gammaLowerTailExpectation n (fun t ↦ t - n)| ≤
      (n : ℝ) * gammaLowerTailMass n := by
  let A : Set ℝ := Set.Ioo 0 ((n : ℝ) / 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n
  let F : ℝ → ℝ := fun t ↦ w t * (t - n)
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  have hFint : IntegrableOn F A := by
    exact (gammaWeightedSubN_integrableOn n).mono_set Set.Ioo_subset_Ioi_self
  have hAbsint : IntegrableOn (fun t ↦ |F t|) A := by
    simpa [Real.norm_eq_abs] using hFint.norm
  have hEnvInt : IntegrableOn (fun t ↦ w t * (n : ℝ)) A := by
    have hbase : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * t ^ 0) A :=
      (gammaWeightedPow_integrableOn n 0).mono_set (by
        intro t ht
        exact ht.1)
    have hmul := hbase.mul_const (n : ℝ)
    refine hmul.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    simp only [w, pow_zero, mul_one]
  have hpoint : ∀ t ∈ A, |F t| ≤ w t * (n : ℝ) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have htn : t ≤ (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := by positivity
      linarith [ht.2]
    have hw : 0 ≤ w t := by
      exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    change |w t * (t - (n : ℝ))| ≤ w t * (n : ℝ)
    rw [abs_mul, abs_of_nonneg hw, abs_of_nonpos (sub_nonpos.mpr htn)]
    gcongr
    linarith
  have hnorm := norm_integral_le_integral_norm
    (f := F) (μ := volume.restrict A)
  have hnorm' : |∫ t in A, F t| ≤ ∫ t in A, |F t| := by
    simpa [Real.norm_eq_abs] using hnorm
  have hmono : (∫ t in A, |F t|) ≤
      ∫ t in A, w t * (n : ℝ) :=
    setIntegral_mono_on hAbsint hEnvInt measurableSet_Ioo hpoint
  rw [gammaLowerTailExpectation, gammaLowerTailMass,
    gammaLowerTailExpectation]
  change |(1 / (n.factorial : ℝ)) * ∫ t in A, F t| ≤
    (n : ℝ) * ((1 / (n.factorial : ℝ)) *
      ∫ t in A, w t * 1)
  rw [abs_mul, abs_of_nonneg hfac]
  calc
    (1 / (n.factorial : ℝ)) * |∫ t in A, F t| ≤
        (1 / (n.factorial : ℝ)) * ∫ t in A, |F t| :=
      mul_le_mul_of_nonneg_left hnorm' hfac
    _ ≤ (1 / (n.factorial : ℝ)) *
        ∫ t in A, w t * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hmono hfac
    _ = (n : ℝ) * ((1 / (n.factorial : ℝ)) *
        ∫ t in A, w t * 1) := by
      rw [integral_mul_const]
      ring

/-- The centered first moment on the upper event differs from its full value
`1` only by the omitted lower tail. -/
theorem abs_gammaUpperTailExpectation_sub_n_sub_one_le {n : ℕ}
    (hn : 1 ≤ n) :
    |gammaUpperTailExpectation n (fun t ↦ t - n) - 1| ≤
      (n : ℝ) * gammaLowerTailMass n := by
  have hsplit := gammaExpectation_eq_lower_add_upper hn
    (fun t : ℝ ↦ t - n) (gammaWeightedSubN_integrableOn n)
  rw [gammaExpectation_sub_n] at hsplit
  have hlower := abs_gammaLowerTailExpectation_sub_n_le hn
  rw [show gammaUpperTailExpectation n (fun t ↦ t - n) - 1 =
      -gammaLowerTailExpectation n (fun t ↦ t - n) by linarith]
  simpa using hlower

/-- Restricting to the upper event can only decrease the nonnegative second
centered moment. -/
theorem gammaUpperTailExpectation_sub_n_sq_le {n : ℕ} (hn : 1 ≤ n) :
    gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 2) ≤ n + 2 := by
  have hsplit := gammaExpectation_eq_lower_add_upper hn
    (fun t : ℝ ↦ (t - n) ^ 2) (gammaWeightedSubNSq_integrableOn n)
  rw [gammaExpectation_sub_n_sq] at hsplit
  have hlower : 0 ≤ gammaLowerTailExpectation n
      (fun t : ℝ ↦ (t - n) ^ 2) := by
    rw [gammaLowerTailExpectation]
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioo
    intro t ht
    exact mul_nonneg
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.1.le n)) (sq_nonneg _)
  linarith

theorem gammaUpperTailExpectation_sub_n_fourth_le {n : ℕ} (hn : 1 ≤ n) :
    gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 4) ≤
      3 * (n : ℝ) ^ 2 + 26 * n + 24 := by
  have hsplit := gammaExpectation_eq_lower_add_upper hn
    (fun t : ℝ ↦ (t - n) ^ 4) (gammaWeightedSubNFourth_integrableOn n)
  rw [gammaExpectation_sub_n_fourth] at hsplit
  have hlower : 0 ≤ gammaLowerTailExpectation n
      (fun t : ℝ ↦ (t - n) ^ 4) := by
    rw [gammaLowerTailExpectation]
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioo
    intro t ht
    have hpow : 0 ≤ (t - (n : ℝ)) ^ 4 := by
      nlinarith [sq_nonneg ((t - (n : ℝ)) ^ 2)]
    exact mul_nonneg
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.1.le n))
      hpow
  linarith

/-- Domination by the centered square gives integrability on the upper Gamma
event. -/
theorem gammaUpperWeighted_integrable_of_abs_le_centered_sq {n : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hcont : ContinuousOn f (Set.Ici ((n : ℝ) / 2)))
    (hbound : ∀ t ∈ Set.Ici ((n : ℝ) / 2),
      |f t| ≤ K * (t - n) ^ 2) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t)
      (Set.Ici ((n : ℝ) / 2)) := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n
  have ha : (0 : ℝ) < (n : ℝ) / 2 := by
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    positivity
  have hAsub : A ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le ha ht
  have hsqint : IntegrableOn
      (fun t : ℝ ↦ w t * (t - n) ^ 2) A := by
    exact (gammaWeightedSubNSq_integrableOn n).mono_set hAsub
  have hdomint : IntegrableOn
      (fun t : ℝ ↦ (w t * (t - n) ^ 2) * K) A := hsqint.mul_const K
  have hwcont : ContinuousOn w A := by
    dsimp only [w, A]
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ w t * f t) (volume.restrict A) :=
    (hwcont.mul hcont).aestronglyMeasurable measurableSet_Ici
  have hdom : ∀ᵐ t ∂(volume.restrict A),
      ‖w t * f t‖ ≤ (w t * (t - n) ^ 2) * K := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := (le_trans ha.le ht)
    have hw : 0 ≤ w t := mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    calc
      w t * |f t| ≤ w t * (K * (t - n) ^ 2) := by
        gcongr
        exact hbound t ht
      _ = (w t * (t - n) ^ 2) * K := by ring
  exact Integrable.mono' hdomint hmeas hdom

/-- A reusable restricted-expectation estimate: any continuous function
bounded by `K (T-n)²` has upper Gamma expectation at most `K(n+2)` in
absolute value. -/
theorem abs_gammaUpperTailExpectation_le_centered_sq {n : ℕ}
    (hn : 1 ≤ n) {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn f (Set.Ici ((n : ℝ) / 2)))
    (hbound : ∀ t ∈ Set.Ici ((n : ℝ) / 2),
      |f t| ≤ K * (t - n) ^ 2) :
    |gammaUpperTailExpectation n f| ≤ K * ((n : ℝ) + 2) := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  have hfint : IntegrableOn (fun t ↦ w t * f t) A :=
    gammaUpperWeighted_integrable_of_abs_le_centered_sq hn hK hcont hbound
  have habsint : IntegrableOn (fun t ↦ |w t * f t|) A := by
    simpa [Real.norm_eq_abs] using hfint.norm
  have hsqint : IntegrableOn (fun t ↦ w t * (t - n) ^ 2) A := by
    have ha : (0 : ℝ) < (n : ℝ) / 2 := by
      have hnR : (0 : ℝ) < n := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
      positivity
    exact (gammaWeightedSubNSq_integrableOn n).mono_set (fun t ht ↦
      lt_of_lt_of_le ha ht)
  have hdomint : IntegrableOn
      (fun t ↦ (w t * (t - n) ^ 2) * K) A := hsqint.mul_const K
  have hpoint : ∀ t ∈ A,
      |w t * f t| ≤ (w t * (t - n) ^ 2) * K := by
    intro t ht
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ w t := mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [abs_mul, abs_of_nonneg hw]
    calc
      w t * |f t| ≤ w t * (K * (t - n) ^ 2) := by
        gcongr
        exact hbound t ht
      _ = (w t * (t - n) ^ 2) * K := by ring
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ w t * f t) (μ := volume.restrict A)
  have hnorm' : |∫ t in A, w t * f t| ≤
      ∫ t in A, |w t * f t| := by
    simpa [Real.norm_eq_abs] using hnorm
  have hmono : (∫ t in A, |w t * f t|) ≤
      ∫ t in A, (w t * (t - n) ^ 2) * K :=
    setIntegral_mono_on habsint hdomint measurableSet_Ici hpoint
  rw [gammaUpperTailExpectation, abs_mul, abs_of_nonneg hfac]
  change (1 / (n.factorial : ℝ)) *
      |∫ t in A, w t * f t| ≤ K * ((n : ℝ) + 2)
  calc
    (1 / (n.factorial : ℝ)) * |∫ t in A, w t * f t| ≤
        (1 / (n.factorial : ℝ)) * ∫ t in A, |w t * f t| :=
      mul_le_mul_of_nonneg_left hnorm' hfac
    _ ≤ (1 / (n.factorial : ℝ)) *
        ∫ t in A, (w t * (t - n) ^ 2) * K :=
      mul_le_mul_of_nonneg_left hmono hfac
    _ = K * gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 2) := by
      rw [integral_mul_const, gammaUpperTailExpectation]
      ring
    _ ≤ K * ((n : ℝ) + 2) := by
      gcongr
      exact gammaUpperTailExpectation_sub_n_sq_le hn

theorem gammaUpperTailExpectation_congr {n : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Set.Ici ((n : ℝ) / 2), f t = g t) :
    gammaUpperTailExpectation n f = gammaUpperTailExpectation n g := by
  unfold gammaUpperTailExpectation
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro t ht
  change Real.exp (-t) * t ^ n * f t = Real.exp (-t) * t ^ n * g t
  rw [hfg t ht]

theorem gammaUpperTailExpectation_add {n : ℕ} (f g : ℝ → ℝ)
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t)
      (Set.Ici ((n : ℝ) / 2)))
    (hg : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * g t)
      (Set.Ici ((n : ℝ) / 2))) :
    gammaUpperTailExpectation n (fun t ↦ f t + g t) =
      gammaUpperTailExpectation n f + gammaUpperTailExpectation n g := by
  unfold gammaUpperTailExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (f t + g t)) =
      fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t +
        Real.exp (-t) * t ^ n * g t := by
    funext t
    ring
  rw [hfun, integral_add hf hg]
  ring

theorem gammaUpperTailExpectation_const_mul {n : ℕ}
    (f : ℝ → ℝ) (c : ℝ) :
    gammaUpperTailExpectation n (fun t ↦ c * f t) =
      c * gammaUpperTailExpectation n f := by
  unfold gammaUpperTailExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (c * f t)) =
      fun t : ℝ ↦ c * (Real.exp (-t) * t ^ n * f t) := by
    funext t
    ring
  rw [hfun, integral_const_mul]
  ring

theorem gammaUpperTailExpectation_mono {n : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ}
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t)
      (Set.Ici ((n : ℝ) / 2)))
    (hg : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * g t)
      (Set.Ici ((n : ℝ) / 2)))
    (hfg : ∀ t ∈ Set.Ici ((n : ℝ) / 2), f t ≤ g t) :
    gammaUpperTailExpectation n f ≤ gammaUpperTailExpectation n g := by
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [gammaUpperTailExpectation]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on hf hg measurableSet_Ici
  intro t ht
  have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
  exact mul_le_mul_of_nonneg_left (hfg t ht)
    (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n))

theorem abs_gammaUpperTailExpectation_le_of_abs_le {n : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ}
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t)
      (Set.Ici ((n : ℝ) / 2)))
    (hg : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * g t)
      (Set.Ici ((n : ℝ) / 2)))
    (hfg : ∀ t ∈ Set.Ici ((n : ℝ) / 2), |f t| ≤ g t) :
    |gammaUpperTailExpectation n f| ≤ gammaUpperTailExpectation n g := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n
  have hfac : 0 ≤ (1 / (n.factorial : ℝ)) := by positivity
  have habs : IntegrableOn (fun t ↦ |w t * f t|) A := by
    change IntegrableOn
      (fun t : ℝ ↦ |Real.exp (-t) * t ^ n * f t|)
      (Set.Ici ((n : ℝ) / 2))
    simpa only [Real.norm_eq_abs] using hf.norm
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ w t * f t) (μ := volume.restrict A)
  have hnorm' : |∫ t in A, w t * f t| ≤ ∫ t in A, |w t * f t| := by
    simpa [Real.norm_eq_abs] using hnorm
  have hpoint : ∀ t ∈ A, |w t * f t| ≤ w t * g t := by
    intro t ht
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ w t := mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hfg t ht) hw
  have hmono : (∫ t in A, |w t * f t|) ≤ ∫ t in A, w t * g t :=
    setIntegral_mono_on habs hg measurableSet_Ici hpoint
  rw [gammaUpperTailExpectation, abs_mul, abs_of_nonneg hfac]
  exact (mul_le_mul_of_nonneg_left hnorm' hfac).trans
    (mul_le_mul_of_nonneg_left hmono hfac)

/-- Continuity of the spectral determinant potential on the whole upper
Gamma event. -/
theorem permanentEigenPotential_continuousOn_upperEvent {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hsmall : 4 * s ≤ n) :
    ContinuousOn (permanentEigenPotential E) (Set.Ici ((n : ℝ) / 2)) := by
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  intro x hx
  change (n : ℝ) / 2 ≤ x at hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx
  have hgap : ∀ i : Fin n,
      1 - permanentGramEigenvalue E i / x ^ 2 ≠ 0 := by
    intro i
    have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
    have hsx : 2 * s ≤ x := by linarith
    have hlam := permanentGramEigenvalue_le h hs i
    have hs2 : s ^ 2 ≤ x ^ 2 / 4 := by
      have : s ≤ x / 2 := by linarith
      nlinarith
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hq : permanentGramEigenvalue E i / x ^ 2 ≤ 1 / 4 := by
      apply (div_le_iff₀ hx2).2
      nlinarith
    linarith
  exact (hasDerivAt_permanentEigenPotential E hx0.ne' hgap).continuousAt.continuousWithinAt

/-- Value bounds for the spectral presentation, obtained from the determinant
presentation on the domain where the two are equal. -/
theorem permanentEigenPotential_upperEvent_bounds {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ t : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (ht : (n : ℝ) / 2 ≤ t) :
    0 ≤ permanentEigenPotential E t ∧
      permanentEigenPotential E t ≤ 4 * C₀ * s / n := by
  have hdet := permanentDeterminantPotential_upperEvent_bounds
    hn h hs hC₀ hsmall ht
  have ht0 : 0 < t := lt_of_lt_of_le (by
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    positivity) ht
  have hsle : s ≤ t / 2 := by
    have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
    linarith
  have hratio : s ^ 2 / t ^ 2 < 1 := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have hs2 : s ^ 2 ≤ t ^ 2 / 4 := by nlinarith
    have hle : s ^ 2 / t ^ 2 ≤ (1 / 4 : ℝ) := by
      apply (div_le_iff₀ ht2).2
      nlinarith
    exact lt_of_le_of_lt hle (by norm_num)
  rw [permanentDeterminantPotential_eq_gramEigenvalue_sum h hs ht0 hratio] at hdet
  exact hdet

/-- Explicit second-moment estimate for the displacement of the determinant
potential on the upper Gamma event. -/
theorem gammaUpperTailExpectation_permanentEigenPotential_sub_sq_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n) :
    gammaUpperTailExpectation n
        (fun t ↦ (permanentEigenPotential E t -
          permanentEigenPotential E n) ^ 2) ≤
      2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) +
        2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
          (3 * (n : ℝ) ^ 2 + 26 * n + 24) := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let X : ℝ → ℝ := fun t ↦
    permanentEigenPotential E t - permanentEigenPotential E n
  let L : ℝ := 16 * C₀ * s / (n : ℝ) ^ 2
  let K : ℝ := 384 * C₀ * s / (n : ℝ) ^ 3
  let H : ℝ → ℝ := fun t ↦
    2 * L ^ 2 * (t - n) ^ 2 + 2 * K ^ 2 * (t - n) ^ 4
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hL : 0 ≤ L := by positivity
  have hK : 0 ≤ K := by positivity
  have hd : |permanentEigenPotentialDeriv E n| ≤ L := by
    exact abs_permanentEigenPotentialDeriv_upperEvent_le hn h hs hC₀ hsmall
      (by linarith : (n : ℝ) / 2 ≤ n)
  have hXcont : ContinuousOn X A := by
    exact (permanentEigenPotential_continuousOn_upperEvent hn h hs hsmall).sub
      continuousOn_const
  have hpoint : ∀ t ∈ A, X t ^ 2 ≤ H t := by
    intro t ht
    have hrem := permanentEigenPotential_upperEvent_taylor
      hn h hs hC₀ hsmall ht
    have htri : |X t| ≤ L * |t - (n : ℝ)| + K * (t - n) ^ 2 := by
      calc
        |X t| = |(X t - permanentEigenPotentialDeriv E n * (t - n)) +
            permanentEigenPotentialDeriv E n * (t - n)| := by
              congr 1
              ring
        _ ≤ |X t - permanentEigenPotentialDeriv E n * (t - n)| +
            |permanentEigenPotentialDeriv E n| * |t - n| := by
              simpa [abs_mul] using abs_add_le
                (X t - permanentEigenPotentialDeriv E n * (t - n))
                (permanentEigenPotentialDeriv E n * (t - n))
        _ ≤ K * (t - n) ^ 2 + L * |t - n| :=
          add_le_add hrem (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
        _ = L * |t - n| + K * (t - n) ^ 2 := by ring
    have hright : 0 ≤ L * |t - (n : ℝ)| + K * (t - n) ^ 2 := by positivity
    calc
      X t ^ 2 = |X t| ^ 2 := by rw [sq_abs]
      _ ≤ (L * |t - (n : ℝ)| + K * (t - n) ^ 2) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ 2 * (L * |t - (n : ℝ)|) ^ 2 +
          2 * (K * (t - n) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg
          (L * |t - (n : ℝ)| - K * (t - n) ^ 2)]
      _ = H t := by
        simp only [H]
        rw [mul_pow, mul_pow, sq_abs]
        ring
  have hAsub : A ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have h2int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n) ^ 2) A :=
    (gammaWeightedSubNSq_integrableOn n).mono_set hAsub
  have h4int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n) ^ 4) A :=
    (gammaWeightedSubNFourth_integrableOn n).mono_set hAsub
  have hHint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * H t) A := by
    have hsum := (h2int.mul_const (2 * L ^ 2)).add
      (h4int.mul_const (2 * K ^ 2))
    refine hsum.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp only [Pi.add_apply, H]
    ring
  have hXsqInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t ^ 2) A := by
    have hwcont : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n) A := by fun_prop
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t ^ 2)
        (volume.restrict A) :=
      (hwcont.mul (hXcont.pow 2)).aestronglyMeasurable measurableSet_Ici
    apply Integrable.mono' hHint hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ Real.exp (-t) * t ^ n :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw,
      abs_of_nonneg (sq_nonneg (X t))]
    exact mul_le_mul_of_nonneg_left (hpoint t ht) hw
  have hmono := gammaUpperTailExpectation_mono hn hXsqInt hHint hpoint
  have hHeq : gammaUpperTailExpectation n H =
      2 * L ^ 2 * gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 2) +
        2 * K ^ 2 * gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 4) := by
    calc
      gammaUpperTailExpectation n H = gammaUpperTailExpectation n
          (fun t ↦ 2 * L ^ 2 * (t - n) ^ 2 +
            2 * K ^ 2 * (t - n) ^ 4) := by rfl
      _ = gammaUpperTailExpectation n (fun t ↦ 2 * L ^ 2 * (t - n) ^ 2) +
          gammaUpperTailExpectation n (fun t ↦ 2 * K ^ 2 * (t - n) ^ 4) := by
        apply gammaUpperTailExpectation_add
        · have hmul := h2int.const_mul (2 * L ^ 2)
          refine hmul.congr ?_
          filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
          ring
        · have hmul := h4int.const_mul (2 * K ^ 2)
          refine hmul.congr ?_
          filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
          ring
      _ = _ := by rw [gammaUpperTailExpectation_const_mul,
        gammaUpperTailExpectation_const_mul]
  calc
    gammaUpperTailExpectation n (fun t ↦
        (permanentEigenPotential E t - permanentEigenPotential E n) ^ 2) =
      gammaUpperTailExpectation n (fun t ↦ X t ^ 2) := by rfl
    _ ≤ gammaUpperTailExpectation n H := hmono
    _ = 2 * L ^ 2 * gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 2) +
        2 * K ^ 2 * gammaUpperTailExpectation n (fun t ↦ (t - n) ^ 4) := hHeq
    _ ≤ 2 * L ^ 2 * ((n : ℝ) + 2) +
        2 * K ^ 2 * (3 * (n : ℝ) ^ 2 + 26 * n + 24) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (gammaUpperTailExpectation_sub_n_sq_le hn)
          (by positivity)
      · exact mul_le_mul_of_nonneg_left (gammaUpperTailExpectation_sub_n_fourth_le hn)
          (by positivity)
    _ = _ := by rfl

theorem gammaLowerTailMass_nonneg (n : ℕ) : 0 ≤ gammaLowerTailMass n := by
  rw [gammaLowerTailMass, gammaLowerTailExpectation]
  apply mul_nonneg (by positivity)
  apply setIntegral_nonneg measurableSet_Ioo
  intro t ht
  exact mul_nonneg
    (mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.1.le n)) (by norm_num)

/-- Explicit finite version of the linear Gamma-averaging estimate for the
determinant potential.  The first term is the Taylor remainder, and the
second is precisely the omitted lower-tail correction to the centered first
moment. -/
theorem gammaUpperTailExpectation_permanentEigenPotential_sub_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 1 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n) :
    |gammaUpperTailExpectation n
        (fun t ↦ permanentEigenPotential E t - permanentEigenPotential E n) -
          permanentEigenPotentialDeriv E n| ≤
      (384 * C₀ * s / (n : ℝ) ^ 3) * ((n : ℝ) + 2) +
        (16 * C₀ * s / (n : ℝ) ^ 2) *
          ((n : ℝ) * gammaLowerTailMass n) := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let d : ℝ := permanentEigenPotentialDeriv E n
  let K : ℝ := 384 * C₀ * s / (n : ℝ) ^ 3
  let R : ℝ → ℝ := fun t ↦
    permanentEigenPotential E t - permanentEigenPotential E n - d * (t - n)
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hK : 0 ≤ K := by positivity
  have hgap : ∀ x ∈ A, ∀ i : Fin n,
      1 - permanentGramEigenvalue E i / x ^ 2 ≠ 0 := by
    intro x hx i
    change (n : ℝ) / 2 ≤ x at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx
    have hsx : 2 * s ≤ x := by
      have hsquarter : s ≤ (n : ℝ) / 4 := by linarith
      linarith
    have hlam := permanentGramEigenvalue_le h hs i
    have hs2 : s ^ 2 ≤ x ^ 2 / 4 := by
      have : s ≤ x / 2 := by linarith
      nlinarith
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hq : permanentGramEigenvalue E i / x ^ 2 ≤ 1 / 4 := by
      apply (div_le_iff₀ hx2).2
      nlinarith
    linarith
  have hDcont : ContinuousOn (permanentEigenPotential E) A := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le
      (by positivity : (0 : ℝ) < (n : ℝ) / 2) hx).ne'
    exact (hasDerivAt_permanentEigenPotential E hx0 (hgap x hx)).continuousAt.continuousWithinAt
  have hRcont : ContinuousOn R A := by
    exact (hDcont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hRbound : ∀ t ∈ A, |R t| ≤ K * (t - n) ^ 2 := by
    intro t ht
    exact permanentEigenPotential_upperEvent_taylor hn h hs hC₀ hsmall ht
  have hRavg : |gammaUpperTailExpectation n R| ≤ K * ((n : ℝ) + 2) :=
    abs_gammaUpperTailExpectation_le_centered_sq hn hK hRcont hRbound
  have hRint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * R t) A :=
    gammaUpperWeighted_integrable_of_abs_le_centered_sq hn hK hRcont hRbound
  have hA_sub : A ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hdeltaInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t - n)) A :=
    (gammaWeightedSubN_integrableOn n).mono_set hA_sub
  have hdeltadInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (d * (t - n))) A := by
    have hmul := hdeltaInt.const_mul d
    refine hmul.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    ring
  have hdecomp : gammaUpperTailExpectation n
      (fun t ↦ permanentEigenPotential E t - permanentEigenPotential E n) =
      gammaUpperTailExpectation n R +
        d * gammaUpperTailExpectation n (fun t ↦ t - n) := by
    calc
      gammaUpperTailExpectation n
          (fun t ↦ permanentEigenPotential E t - permanentEigenPotential E n) =
        gammaUpperTailExpectation n (fun t ↦ R t + d * (t - n)) := by
          apply gammaUpperTailExpectation_congr
          intro t ht
          simp only [R]
          ring
      _ = gammaUpperTailExpectation n R +
          gammaUpperTailExpectation n (fun t ↦ d * (t - n)) :=
        gammaUpperTailExpectation_add R (fun t ↦ d * (t - n)) hRint hdeltadInt
      _ = gammaUpperTailExpectation n R +
          d * gammaUpperTailExpectation n (fun t ↦ t - n) := by
        rw [gammaUpperTailExpectation_const_mul]
  have hd : |d| ≤ 16 * C₀ * s / (n : ℝ) ^ 2 := by
    exact abs_permanentEigenPotentialDeriv_upperEvent_le hn h hs hC₀ hsmall
      (by linarith : (n : ℝ) / 2 ≤ n)
  have hdelta := abs_gammaUpperTailExpectation_sub_n_sub_one_le hn
  rw [hdecomp]
  rw [show permanentEigenPotentialDeriv E n = d by rfl]
  rw [show gammaUpperTailExpectation n R +
      d * gammaUpperTailExpectation n (fun t ↦ t - n) - d =
      gammaUpperTailExpectation n R +
        d * (gammaUpperTailExpectation n (fun t ↦ t - n) - 1) by ring]
  calc
    |gammaUpperTailExpectation n R +
        d * (gammaUpperTailExpectation n (fun t ↦ t - n) - 1)| ≤
      |gammaUpperTailExpectation n R| +
        |d| * |gammaUpperTailExpectation n (fun t ↦ t - n) - 1| := by
        simpa [abs_mul] using abs_add_le
          (gammaUpperTailExpectation n R)
          (d * (gammaUpperTailExpectation n (fun t ↦ t - n) - 1))
    _ ≤ K * ((n : ℝ) + 2) +
        (16 * C₀ * s / (n : ℝ) ^ 2) *
          ((n : ℝ) * gammaLowerTailMass n) := by
      apply add_le_add hRavg
      calc
        |d| * |gammaUpperTailExpectation n (fun t ↦ t - n) - 1| ≤
            (16 * C₀ * s / (n : ℝ) ^ 2) *
              |gammaUpperTailExpectation n (fun t ↦ t - n) - 1| := by
          exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ ≤ (16 * C₀ * s / (n : ℝ) ^ 2) *
            ((n : ℝ) * gammaLowerTailMass n) := by
          exact mul_le_mul_of_nonneg_left hdelta (by positivity)
    _ = _ := by rfl

/-- A fully elementary exponential-to-polynomial comparison used to absorb
the explicit lower Gamma tail. -/
theorem fifteen_sixteenths_pow_le_inv_sq {n : ℕ} (hn : 256 ≤ n) :
    (15 / 16 : ℝ) ^ n ≤ 1 / (n : ℝ) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [div_pow]
  | succ n hn ih =>
      have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 256) hn)
      have hsuccR : (0 : ℝ) < n + 1 := by positivity
      rw [pow_succ]
      calc
        (15 / 16 : ℝ) ^ n * (15 / 16 : ℝ) ≤
            (1 / (n : ℝ) ^ 2) * (15 / 16 : ℝ) := by
          exact mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (sq_pos_of_pos hnR)).2
          field_simp [hnR.ne', hsuccR.ne']
          push_cast
          have hn256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith

/-- Polynomial form of Gamma averaging for the determinant potential.  This
is the paper's `O(C₀ s/n²)` conclusion with an explicit universal constant
and a finite threshold. -/
theorem gammaUpperTailExpectation_permanentEigenPotential_sub_le_polynomial
    {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 256 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n) :
    |gammaUpperTailExpectation n
        (fun t ↦ permanentEigenPotential E t - permanentEigenPotential E n) -
          permanentEigenPotentialDeriv E n| ≤
      1160 * C₀ * s / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hraw := gammaUpperTailExpectation_permanentEigenPotential_sub_le
    hn1 h hs hC₀ hsmall
  have hmass := gammaLowerTailMass_le hn1
  have hgeom := fifteen_sixteenths_pow_le_inv_sq hn
  have hfirst :
      (384 * C₀ * s / (n : ℝ) ^ 3) * ((n : ℝ) + 2) ≤
        1152 * C₀ * s / (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hcs : 0 ≤ C₀ * s := mul_nonneg hC₀ hs
    have hnne : (n : ℝ) ≠ 0 := hnR.ne'
    field_simp [hnne]
    nlinarith
  have hsecond :
      (16 * C₀ * s / (n : ℝ) ^ 2) *
          ((n : ℝ) * gammaLowerTailMass n) ≤
        8 * C₀ * s / (n : ℝ) ^ 2 := by
    calc
      (16 * C₀ * s / (n : ℝ) ^ 2) *
          ((n : ℝ) * gammaLowerTailMass n) ≤
        (16 * C₀ * s / (n : ℝ) ^ 2) *
          ((n : ℝ) * (((n : ℝ) / 2) * (15 / 16 : ℝ) ^ n)) := by
            gcongr
      _ = 8 * C₀ * s * (15 / 16 : ℝ) ^ n := by
        field_simp [hnR.ne']
        ring
      _ ≤ 8 * C₀ * s * (1 / (n : ℝ) ^ 2) := by
        gcongr
      _ = 8 * C₀ * s / (n : ℝ) ^ 2 := by ring
  exact hraw.trans (by
    calc
      (384 * C₀ * s / (n : ℝ) ^ 3) * ((n : ℝ) + 2) +
          (16 * C₀ * s / (n : ℝ) ^ 2) *
            ((n : ℝ) * gammaLowerTailMass n) ≤
        1152 * C₀ * s / (n : ℝ) ^ 2 +
          8 * C₀ * s / (n : ℝ) ^ 2 := add_le_add hfirst hsecond
      _ = 1160 * C₀ * s / (n : ℝ) ^ 2 := by ring)

/-- Exponential Gamma averaging with every error term explicit.  This is the
literal analytic content of the paper's Gamma-averaging lemma before the
last routine absorption of the displayed second moment and lower-tail mass.
-/
theorem gammaUpperTailExpectation_exp_permanentEigenPotential_sub_le
    {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 256 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (hexpsmall : 4 * C₀ * s ≤ n) :
    |gammaUpperTailExpectation n
        (fun t ↦ Real.exp (permanentEigenPotential E t) - 1) -
          (Real.exp (permanentEigenPotential E n) - 1)| ≤
      Real.exp (permanentEigenPotential E n) *
        (1176 * C₀ * s / (n : ℝ) ^ 2 +
          (2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) +
            2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
              (3 * (n : ℝ) ^ 2 + 26 * n + 24))) +
        |Real.exp (permanentEigenPotential E n) - 1| * gammaLowerTailMass n := by
  let A : Set ℝ := Set.Ici ((n : ℝ) / 2)
  let Dn : ℝ := permanentEigenPotential E n
  let X : ℝ → ℝ := fun t ↦ permanentEigenPotential E t - Dn
  let Q : ℝ → ℝ := fun t ↦ Real.exp (X t) - 1 - X t
  let V : ℝ :=
    2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) +
      2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
        (3 * (n : ℝ) ^ 2 + 26 * n + 24)
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hU : 4 * C₀ * s / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hnR).2
    simpa using hexpsmall
  have hDbound : ∀ t ∈ A,
      0 ≤ permanentEigenPotential E t ∧
        permanentEigenPotential E t ≤ 4 * C₀ * s / n := by
    intro t ht
    exact permanentEigenPotential_upperEvent_bounds hn1 h hs hC₀ hsmall ht
  have hDn : 0 ≤ Dn ∧ Dn ≤ 4 * C₀ * s / n := by
    exact permanentEigenPotential_upperEvent_bounds hn1 h hs hC₀ hsmall
      (by linarith : (n : ℝ) / 2 ≤ n)
  have hXbound : ∀ t ∈ A, |X t| ≤ 1 := by
    intro t ht
    have hDt := hDbound t ht
    rw [abs_le]
    constructor <;> dsimp only [X, Dn] <;> linarith
  have hQpoint : ∀ t ∈ A, |Q t| ≤ X t ^ 2 := by
    intro t ht
    have hq := Real.abs_exp_sub_one_sub_id_le (x := X t) (by
      simpa [Real.norm_eq_abs] using hXbound t ht)
    simpa only [Q] using hq
  have hDcont := permanentEigenPotential_continuousOn_upperEvent hn1 h hs hsmall
  have hXcont : ContinuousOn X A := hDcont.sub continuousOn_const
  have hQcont : ContinuousOn Q A := by
    exact ((Real.continuous_exp.comp_continuousOn hXcont).sub continuousOn_const).sub hXcont
  have hAsub : A ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (n : ℝ) / 2) ht
  have hwint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n) A := by
    have hbase := (gammaWeightedPow_integrableOn n 0).mono_set hAsub
    refine hbase.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp
  have hwcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n) A := by
    fun_prop
  have hXint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t) A := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t) (volume.restrict A) :=
      (hwcont.mul hXcont).aestronglyMeasurable measurableSet_Ici
    apply Integrable.mono' hwint hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ Real.exp (-t) * t ^ n :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    nlinarith [hXbound t ht]
  have hXsqInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t ^ 2) A := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * X t ^ 2) (volume.restrict A) :=
      (hwcont.mul (hXcont.pow 2)).aestronglyMeasurable measurableSet_Ici
    apply Integrable.mono' hwint hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ Real.exp (-t) * t ^ n :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw,
      abs_of_nonneg (sq_nonneg (X t))]
    have hx2 := pow_le_pow_left₀ (abs_nonneg (X t)) (hXbound t ht) 2
    rw [sq_abs, one_pow] at hx2
    simpa using mul_le_mul_of_nonneg_left hx2 hw
  have hQint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Q t) A := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Q t) (volume.restrict A) :=
      (hwcont.mul hQcont).aestronglyMeasurable measurableSet_Ici
    apply Integrable.mono' hwint hmeas
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) ht
    have hw : 0 ≤ Real.exp (-t) * t ^ n :=
      mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht0 n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    have hq := hQpoint t ht
    have hx := hXbound t ht
    have : X t ^ 2 ≤ 1 := by nlinarith [abs_nonneg (X t), sq_abs (X t)]
    exact mul_le_of_le_one_right hw (hq.trans this)
  have hQavg : |gammaUpperTailExpectation n Q| ≤ V := by
    calc
      |gammaUpperTailExpectation n Q| ≤
          gammaUpperTailExpectation n (fun t ↦ X t ^ 2) :=
        abs_gammaUpperTailExpectation_le_of_abs_le hn1 hQint hXsqInt hQpoint
      _ ≤ V := by
        exact gammaUpperTailExpectation_permanentEigenPotential_sub_sq_le
          hn1 h hs hC₀ hsmall
  have hXavg : |gammaUpperTailExpectation n X| ≤
      1176 * C₀ * s / (n : ℝ) ^ 2 := by
    have hlin := gammaUpperTailExpectation_permanentEigenPotential_sub_le_polynomial
      hn h hs hC₀ hsmall
    have hd := abs_permanentEigenPotentialDeriv_upperEvent_le
      hn1 h hs hC₀ hsmall (by linarith : (n : ℝ) / 2 ≤ n)
    calc
      |gammaUpperTailExpectation n X| =
          |(gammaUpperTailExpectation n X - permanentEigenPotentialDeriv E n) +
            permanentEigenPotentialDeriv E n| := by
          congr 1
          all_goals ring
      _ ≤ |gammaUpperTailExpectation n X - permanentEigenPotentialDeriv E n| +
          |permanentEigenPotentialDeriv E n| := abs_add_le _ _
      _ ≤ 1160 * C₀ * s / (n : ℝ) ^ 2 +
          16 * C₀ * s / (n : ℝ) ^ 2 := add_le_add hlin hd
      _ = 1176 * C₀ * s / (n : ℝ) ^ 2 := by ring
  have hXQint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (X t + Q t)) A := by
    have hadd := hXint.add hQint
    refine hadd.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    simp only [Pi.add_apply]
    ring
  have hscaledInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
        (Real.exp Dn * (X t + Q t))) A := by
    have hmul := hXQint.const_mul (Real.exp Dn)
    refine hmul.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    ring
  have hconstInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
        ((Real.exp Dn - 1) * (1 : ℝ))) A := by
    have hmul := hwint.mul_const (Real.exp Dn - 1)
    refine hmul.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    ring
  have hdecomp : gammaUpperTailExpectation n
      (fun t ↦ Real.exp (permanentEigenPotential E t) - 1) =
      Real.exp Dn *
          (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) +
        (Real.exp Dn - 1) * (1 - gammaLowerTailMass n) := by
    calc
      gammaUpperTailExpectation n
          (fun t ↦ Real.exp (permanentEigenPotential E t) - 1) =
        gammaUpperTailExpectation n (fun t ↦
          Real.exp Dn * (X t + Q t) + (Real.exp Dn - 1) * 1) := by
            apply gammaUpperTailExpectation_congr
            intro t ht
            simp only [Q, X, Dn]
            rw [show permanentEigenPotential E t =
                permanentEigenPotential E n +
                  (permanentEigenPotential E t - permanentEigenPotential E n) by ring,
              Real.exp_add]
            ring
      _ = gammaUpperTailExpectation n (fun t ↦ Real.exp Dn * (X t + Q t)) +
          gammaUpperTailExpectation n (fun _t ↦ (Real.exp Dn - 1) * 1) :=
        gammaUpperTailExpectation_add _ _ hscaledInt hconstInt
      _ = Real.exp Dn * gammaUpperTailExpectation n (fun t ↦ X t + Q t) +
          (Real.exp Dn - 1) * gammaUpperTailExpectation n (fun _t ↦ 1) := by
        rw [gammaUpperTailExpectation_const_mul,
          gammaUpperTailExpectation_const_mul]
      _ = Real.exp Dn *
            (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) +
          (Real.exp Dn - 1) * (1 - gammaLowerTailMass n) := by
        rw [gammaUpperTailExpectation_add X Q hXint hQint,
          gammaUpperTailExpectation_one hn1]
  rw [hdecomp]
  change |Real.exp Dn *
      (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) +
        (Real.exp Dn - 1) * (1 - gammaLowerTailMass n) -
          (Real.exp Dn - 1)| ≤ _
  rw [show Real.exp Dn *
      (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) +
        (Real.exp Dn - 1) * (1 - gammaLowerTailMass n) -
          (Real.exp Dn - 1) =
      Real.exp Dn *
        (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) -
          (Real.exp Dn - 1) * gammaLowerTailMass n by ring]
  calc
    |Real.exp Dn *
        (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q) -
          (Real.exp Dn - 1) * gammaLowerTailMass n| ≤
      Real.exp Dn *
          (|gammaUpperTailExpectation n X| + |gammaUpperTailExpectation n Q|) +
        |Real.exp Dn - 1| * gammaLowerTailMass n := by
      calc
        _ ≤ |Real.exp Dn *
              (gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q)| +
            |(Real.exp Dn - 1) * gammaLowerTailMass n| := abs_sub _ _
        _ = Real.exp Dn *
              |gammaUpperTailExpectation n X + gammaUpperTailExpectation n Q| +
            |Real.exp Dn - 1| * gammaLowerTailMass n := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (gammaLowerTailMass_nonneg n)]
        _ ≤ Real.exp Dn *
              (|gammaUpperTailExpectation n X| + |gammaUpperTailExpectation n Q|) +
            |Real.exp Dn - 1| * gammaLowerTailMass n := by
          gcongr
          exact abs_add_le _ _
    _ ≤ Real.exp Dn *
          (1176 * C₀ * s / (n : ℝ) ^ 2 + V) +
        |Real.exp Dn - 1| * gammaLowerTailMass n := by
      gcongr
    _ = _ := by rfl

/-- Clean polynomial form of the exponential Gamma-averaging lemma, with a
single explicit constant. -/
theorem gammaUpperTailExpectation_exp_permanentEigenPotential_sub_le_polynomial
    {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (hn : 256 ≤ n) (h : SmallLineNormConditions E s C₀)
    (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀) (hsmall : 4 * s ≤ n)
    (hexpsmall : 4 * C₀ * s ≤ n) :
    |gammaUpperTailExpectation n
        (fun t ↦ Real.exp (permanentEigenPotential E t) - 1) -
          (Real.exp (permanentEigenPotential E n) - 1)| ≤
      8000 * C₀ * s / (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hn256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hcs : 0 ≤ C₀ * s := mul_nonneg hC₀ hs
  have hcsle : C₀ * s ≤ (n : ℝ) / 4 := by linarith
  have hraw := gammaUpperTailExpectation_exp_permanentEigenPotential_sub_le
    hn h hs hC₀ hsmall hexpsmall
  have hDn := permanentEigenPotential_upperEvent_bounds hn1 h hs hC₀ hsmall
    (by linarith : (n : ℝ) / 2 ≤ n)
  have hDn1 : permanentEigenPotential E n ≤ 1 := by
    apply hDn.2.trans
    apply (div_le_iff₀ hnR).2
    simpa using hexpsmall
  have hexp : Real.exp (permanentEigenPotential E n) ≤ 3 := by
    exact (Real.exp_le_exp.mpr hDn1).trans Real.exp_one_lt_three.le
  have habsexp : |Real.exp (permanentEigenPotential E n) - 1| ≤
      8 * C₀ * s / (n : ℝ) := by
    have hlocal := Real.abs_exp_sub_one_le (x := permanentEigenPotential E n) (by
      rw [abs_of_nonneg hDn.1]
      exact hDn1)
    exact hlocal.trans (by
      have hnne : (n : ℝ) ≠ 0 := hnR.ne'
      rw [show 2 * |permanentEigenPotential E n| =
        2 * permanentEigenPotential E n by rw [abs_of_nonneg hDn.1]]
      convert mul_le_mul_of_nonneg_left hDn.2 (by norm_num : (0 : ℝ) ≤ 2) using 1
      all_goals ring)
  have hmass : gammaLowerTailMass n ≤ 1 / (2 * (n : ℝ)) := by
    have hm := gammaLowerTailMass_le hn1
    have hg := fifteen_sixteenths_pow_le_inv_sq hn
    calc
      gammaLowerTailMass n ≤ ((n : ℝ) / 2) * (15 / 16 : ℝ) ^ n := hm
      _ ≤ ((n : ℝ) / 2) * (1 / (n : ℝ) ^ 2) := by
        gcongr
      _ = 1 / (2 * (n : ℝ)) := by field_simp [hnR.ne']
  have hpoly : 3 * (n : ℝ) ^ 2 + 26 * n + 24 ≤
      4 * (n : ℝ) ^ 2 := by
    nlinarith
  have hVone :
      2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) ≤
        256 * C₀ * s / (n : ℝ) ^ 2 := by
    have hnplus : (n : ℝ) + 2 ≤ 2 * n := by nlinarith
    calc
      2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) ≤
          2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * (2 * n) := by
        gcongr
      _ = 1024 * (C₀ * s) ^ 2 / (n : ℝ) ^ 3 := by
        field_simp [hnR.ne']
        ring
      _ ≤ 256 * C₀ * s / (n : ℝ) ^ 2 := by
        have hnne : (n : ℝ) ≠ 0 := hnR.ne'
        field_simp [hnne]
        nlinarith
  have hVtwo :
      2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
          (3 * (n : ℝ) ^ 2 + 26 * n + 24) ≤
        1152 * C₀ * s / (n : ℝ) ^ 2 := by
    calc
      2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
          (3 * (n : ℝ) ^ 2 + 26 * n + 24) ≤
        2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
          (4 * (n : ℝ) ^ 2) := by
            gcongr
      _ = 1179648 * (C₀ * s) ^ 2 / (n : ℝ) ^ 4 := by
        field_simp [hnR.ne']
        ring
      _ ≤ 294912 * (C₀ * s) / (n : ℝ) ^ 3 := by
        field_simp [hnR.ne']
        nlinarith
      _ ≤ 1152 * C₀ * s / (n : ℝ) ^ 2 := by
        field_simp [hnR.ne']
        nlinarith
  have hV :
      (2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) +
        2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
          (3 * (n : ℝ) ^ 2 + 26 * n + 24)) ≤
      1408 * C₀ * s / (n : ℝ) ^ 2 := by
    calc
      _ ≤ 256 * C₀ * s / (n : ℝ) ^ 2 +
          1152 * C₀ * s / (n : ℝ) ^ 2 := add_le_add hVone hVtwo
      _ = _ := by ring
  have hmass0 : 0 ≤ gammaLowerTailMass n := gammaLowerTailMass_nonneg n
  apply hraw.trans
  calc
    Real.exp (permanentEigenPotential E n) *
        (1176 * C₀ * s / (n : ℝ) ^ 2 +
          (2 * (16 * C₀ * s / (n : ℝ) ^ 2) ^ 2 * ((n : ℝ) + 2) +
            2 * (384 * C₀ * s / (n : ℝ) ^ 3) ^ 2 *
              (3 * (n : ℝ) ^ 2 + 26 * n + 24))) +
        |Real.exp (permanentEigenPotential E n) - 1| * gammaLowerTailMass n ≤
      3 * (1176 * C₀ * s / (n : ℝ) ^ 2 +
        1408 * C₀ * s / (n : ℝ) ^ 2) +
          (8 * C₀ * s / (n : ℝ)) * (1 / (2 * (n : ℝ))) := by
      gcongr
    _ = 7756 * C₀ * s / (n : ℝ) ^ 2 := by
      field_simp [hnR.ne']
      ring
    _ ≤ 8000 * C₀ * s / (n : ℝ) ^ 2 := by
      have hden : 0 ≤ C₀ * s / (n : ℝ) ^ 2 := by positivity
      convert mul_le_mul_of_nonneg_right (by norm_num : (7756 : ℝ) ≤ 8000) hden using 1 <;>
        ring

end LatinRectangles
