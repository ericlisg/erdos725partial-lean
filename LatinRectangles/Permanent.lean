import LatinRectangles.Incidence
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The matching polynomial and its Gamma representation

This file begins the universal analytic component of the paper.  We use an
equivalent completion-normalized presentation of the matching polynomial:
a matching is completed to a permutation, and division by the number of
completions removes the overcount.  This presentation makes the Gamma
identity a direct finite algebraic calculation.
-/

open scoped BigOperators
open Set MeasureTheory

namespace LatinRectangles

/-- The paper's row/column line-norm hypotheses, with an explicit common
upper bound `s`. -/
structure SmallLineNormConditions {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (s C₀ : ℝ) : Prop where
  row_sum_zero : ∀ i, ∑ j, E i j = 0
  column_sum_zero : ∀ j, ∑ i, E i j = 0
  shifted_nonneg : ∀ i j, 0 ≤ 1 + E i j
  entry_abs_le : ∀ i j, |E i j| ≤ C₀
  row_l1_le : ∀ i, (∑ j, |E i j|) ≤ s
  column_l1_le : ∀ j, (∑ i, |E i j|) ≤ s

theorem SmallLineNormConditions.s_nonneg {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hn : 0 < n) : 0 ≤ s := by
  let i : Fin n := ⟨0, hn⟩
  exact le_trans (by positivity : 0 ≤ ∑ j, |E i j|) (h.row_l1_le i)

/-- The inverse moments of a Gamma variable with shape `n+1` and rate one. -/
noncomputable def gammaInverseMoment (n r : ℕ) : ℝ :=
  ((n - r).factorial : ℝ) / (n.factorial : ℝ)

/-- A completion-normalized version of the matching partition function
`Z_E(z)`.  Each matching on the row set `S` occurs once for each completion
to a permutation and is divided by the number `(n-|S|)!` of completions. -/
noncomputable def matchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      z ^ S.card * (∏ i ∈ S, E (σ i) i) /
        ((n - S.card).factorial : ℝ)

/-- The finite inverse-moment average of the matching partition function.
The next theorem identifies this with the actual Gamma average, once the
inverse-moment integral is substituted. -/
noncomputable def gammaAveragedMatchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      gammaInverseMoment n S.card * (∏ i ∈ S, E (σ i) i) /
        ((n - S.card).factorial : ℝ)

theorem factorial_cast_ne_zero (m : ℕ) : ((m.factorial : ℕ) : ℝ) ≠ 0 := by
  positivity

/-- Expansion of a product of `1+E` over a fixed permutation. -/
theorem prod_one_add_eq_powerset {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (∏ i, (1 + E (σ i) i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i ∈ S, E (σ i) i := by
  classical
  calc
    (∏ i, (1 + E (σ i) i)) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)),
          (E (σ i) i + 1) := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, E (σ i) i) *
            ∏ _i ∈ (Finset.univ : Finset (Fin n)) \ S, (1 : ℝ) := by
      exact Finset.prod_add (fun i ↦ E (σ i) i) (fun _ ↦ (1 : ℝ))
        Finset.univ
    _ = _ := by simp

/-- Lemma 2.1, in exact finite inverse-moment form. -/
theorem gammaAveragedMatchingPartition_eq_permanent {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    gammaAveragedMatchingPartition E =
      Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) := by
  classical
  rw [gammaAveragedMatchingPartition, Matrix.permanent]
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := factorial_cast_ne_zero n
  calc
    (∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          gammaInverseMoment n S.card * (∏ i ∈ S, E (σ i) i) /
            ((n - S.card).factorial : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, E (σ i) i) / (n.factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro S hS
      have hsub : S.card ≤ n := by
        have := Finset.card_le_card (Finset.mem_powerset.mp hS)
        simpa using this
      rw [gammaInverseMoment]
      have hsmall : (((n - S.card).factorial : ℕ) : ℝ) ≠ 0 :=
        factorial_cast_ne_zero (n - S.card)
      field_simp [hfac, hsmall]
    _ = (∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ S, E (σ i) i) / (n.factorial : ℝ) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ = (∑ σ : Equiv.Perm (Fin n),
        ∏ i, (1 + E (σ i) i)) / (n.factorial : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      exact (prod_one_add_eq_powerset E σ).symm
    _ = (∑ σ : Equiv.Perm (Fin n),
        ∏ i, (allOnesMatrix n + E) (σ i) i) /
          (n.factorial : ℝ) := by
      rfl

/-- Euler's Gamma integral gives the exact inverse moment used above. -/
theorem gammaInverseMoment_eq_integral {n r : ℕ} (_hr : r ≤ n) :
    gammaInverseMoment n r =
      (1 / (n.factorial : ℝ)) *
        ∫ t : ℝ in Set.Ioi 0,
          Real.exp (-t) * t ^ (n - r) := by
  let m := n - r
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hgamma := Real.Gamma_eq_integral hmpos
  have hfacGamma := Real.Gamma_nat_eq_factorial m
  have hint :
      (∫ t : ℝ in Set.Ioi 0, Real.exp (-t) * t ^ m) =
        (m.factorial : ℝ) := by
    rw [← hfacGamma, hgamma]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    change Real.exp (-t) * t ^ m = Real.exp (-t) * t ^ (m : ℝ)
    rw [Real.rpow_natCast]
  rw [gammaInverseMoment, hint]
  simp only [m]
  ring

/-- Expectation against the Gamma `(n+1,1)` density, written explicitly as
a Lebesgue integral. -/
noncomputable def gammaExpectation (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) * t ^ n * f t

theorem gammaWeight_inverse_pow {n r : ℕ} (hr : r ≤ n)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) * t ^ n * (t⁻¹) ^ r =
      Real.exp (-t) * t ^ (n - r) := by
  rw [pow_sub₀ t ht.ne' hr]
  rw [inv_pow]
  ring

/-- The actual Gamma inverse moment. -/
theorem gammaExpectation_inverse_pow {n r : ℕ} (hr : r ≤ n) :
    gammaExpectation n (fun t ↦ (t⁻¹) ^ r) = gammaInverseMoment n r := by
  rw [gammaExpectation]
  have hint :
      (∫ t : ℝ in Set.Ioi 0,
          Real.exp (-t) * t ^ n * (t⁻¹) ^ r) =
        ∫ t : ℝ in Set.Ioi 0,
          Real.exp (-t) * t ^ (n - r) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact gammaWeight_inverse_pow hr ht
  rw [hint, ← gammaInverseMoment_eq_integral hr]

/-- Integrability needed to move the finite matching sums through the Gamma
integral. -/
theorem gammaWeightedInversePow_integrableOn {n r : ℕ} (hr : r ≤ n) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t⁻¹) ^ r)
      (Set.Ioi 0) := by
  let m := n - r
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ m) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent
      (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
    change Real.exp (-t) * t ^ (m : ℝ) = Real.exp (-t) * t ^ m
    rw [Real.rpow_natCast]
  refine hbase.congr_fun ?_ measurableSet_Ioi
  intro t ht
  exact (gammaWeight_inverse_pow hr ht).symm

theorem gammaExpectation_finset_sum {n : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f i t) (Set.Ioi 0)) :
    gammaExpectation n (fun t ↦ ∑ i ∈ s, f i t) =
      ∑ i ∈ s, gammaExpectation n (f i) := by
  unfold gammaExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
      ∑ i ∈ s, f i t) =
      fun t : ℝ ↦ ∑ i ∈ s, Real.exp (-t) * t ^ n * f i t := by
    funext t
    rw [Finset.mul_sum]
  rw [hfun]
  rw [integral_finset_sum s (fun i hi ↦ hf i hi)]
  rw [Finset.mul_sum]

theorem gammaExpectation_inverse_pow_mul {n r : ℕ} (hr : r ≤ n)
    (c : ℝ) :
    gammaExpectation n (fun t ↦ (t⁻¹) ^ r * c) =
      gammaInverseMoment n r * c := by
  rw [← gammaExpectation_inverse_pow hr]
  unfold gammaExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n *
      ((t⁻¹) ^ r * c)) =
      fun t : ℝ ↦ (Real.exp (-t) * t ^ n * (t⁻¹) ^ r) * c := by
    funext t
    ring
  rw [hfun, integral_mul_const]
  ring

/-- Lemma 2.1 in the paper's literal integral-expectation form. -/
theorem gamma_representation {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    gammaExpectation n (fun t ↦ matchingPartition E t⁻¹) =
      Matrix.permanent (allOnesMatrix n + E) / (n.factorial : ℝ) := by
  classical
  rw [← gammaAveragedMatchingPartition_eq_permanent E]
  simp only [matchingPartition, gammaAveragedMatchingPartition]
  let F : Equiv.Perm (Fin n) → Finset (Fin n) → ℝ → ℝ :=
    fun σ S t ↦ (t⁻¹) ^ S.card * (∏ i ∈ S, E (σ i) i) /
      ((n - S.card).factorial : ℝ)
  have hterm : ∀ (σ : Equiv.Perm (Fin n))
      (S : Finset (Fin n)),
      S ∈ (Finset.univ : Finset (Fin n)).powerset →
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * F σ S t)
        (Set.Ioi 0) := by
    intro σ S hS
    have hcard : S.card ≤ n := by
      have := Finset.card_le_card (Finset.mem_powerset.mp hS)
      simpa using this
    let c : ℝ := (∏ i ∈ S, E (σ i) i) /
      ((n - S.card).factorial : ℝ)
    have hint := gammaWeightedInversePow_integrableOn hcard
    have hmul := hint.mul_const c
    apply hmul.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp only [F, c]
    ring
  calc
    gammaExpectation n (fun t ↦
        ∑ σ : Equiv.Perm (Fin n),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (t⁻¹) ^ S.card * (∏ i ∈ S, E (σ i) i) /
              ((n - S.card).factorial : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n),
        gammaExpectation n (fun t ↦
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            F σ S t) := by
      apply gammaExpectation_finset_sum
      intro σ _
      have hs : IntegrableOn
          (fun t : ℝ ↦
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              Real.exp (-t) * t ^ n * F σ S t)
          (Set.Ioi 0) := by
        apply integrable_finset_sum
        intro S hS
        exact hterm σ S hS
      apply hs.congr
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      rw [Finset.mul_sum]
    _ = ∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          gammaInverseMoment n S.card * (∏ i ∈ S, E (σ i) i) /
            ((n - S.card).factorial : ℝ) := by
      apply Finset.sum_congr rfl
      intro σ _
      calc
        gammaExpectation n (fun t ↦
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              F σ S t) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            gammaExpectation n (F σ S) := by
          apply gammaExpectation_finset_sum
          intro S hS
          exact hterm σ S hS
        _ = _ := by
          apply Finset.sum_congr rfl
          intro S hS
          have hcard : S.card ≤ n := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hS)
            simpa using this
          rw [show F σ S = fun t ↦ (t⁻¹) ^ S.card *
              ((∏ i ∈ S, E (σ i) i) /
                ((n - S.card).factorial : ℝ)) by
            funext t
            simp only [F]
            ring]
          rw [gammaExpectation_inverse_pow_mul hcard]
          ring

/-! ## Positive Gamma moments used in the averaging step -/

theorem gammaWeightedPow_integrableOn (n r : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * t ^ r)
      (Set.Ioi 0) := by
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ (n + r)) (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent
      (show (0 : ℝ) < ((n + r : ℕ) : ℝ) + 1 by positivity)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [show (((n + r : ℕ) : ℝ) + 1 - 1) = ((n + r : ℕ) : ℝ) by ring]
    change Real.exp (-t) * t ^ ((n + r : ℕ) : ℝ) =
      Real.exp (-t) * t ^ (n + r)
    rw [Real.rpow_natCast]
  refine hbase.congr_fun ?_ measurableSet_Ioi
  intro t _
  change Real.exp (-t) * t ^ (n + r) =
    Real.exp (-t) * t ^ n * t ^ r
  rw [pow_add]
  ring

/-- The ordinary moments of the Gamma `(n+1,1)` density. -/
theorem gammaExpectation_pow (n r : ℕ) :
    gammaExpectation n (fun t ↦ t ^ r) =
      ((n + r).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [gammaExpectation]
  have hgamma := Real.Gamma_eq_integral
    (show (0 : ℝ) < ((n + r : ℕ) : ℝ) + 1 by positivity)
  have hfac := Real.Gamma_nat_eq_factorial (n + r)
  have hint :
      (∫ t : ℝ in Set.Ioi 0,
          Real.exp (-t) * t ^ n * t ^ r) =
        ((n + r).factorial : ℝ) := by
    rw [← hfac, hgamma]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [show (((n + r : ℕ) : ℝ) + 1 - 1) = ((n + r : ℕ) : ℝ) by ring]
    change Real.exp (-t) * t ^ n * t ^ r =
      Real.exp (-t) * t ^ ((n + r : ℕ) : ℝ)
    rw [Real.rpow_natCast, pow_add]
    ring
  rw [hint]
  ring

theorem gammaExpectation_pow_mul (n r : ℕ) (c : ℝ) :
    gammaExpectation n (fun t ↦ t ^ r * c) =
      (((n + r).factorial : ℝ) / (n.factorial : ℝ)) * c := by
  rw [← gammaExpectation_pow n r]
  unfold gammaExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t ^ r * c)) =
      fun t : ℝ ↦ (Real.exp (-t) * t ^ n * t ^ r) * c := by
    funext t
    ring
  rw [hfun, integral_mul_const]
  ring

theorem gammaExpectation_add {n : ℕ} (f g : ℝ → ℝ)
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t) (Set.Ioi 0))
    (hg : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * g t) (Set.Ioi 0)) :
    gammaExpectation n (fun t ↦ f t + g t) =
      gammaExpectation n f + gammaExpectation n g := by
  unfold gammaExpectation
  have hfun : (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (f t + g t)) =
      fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t +
        Real.exp (-t) * t ^ n * g t := by
    funext t
    ring
  rw [hfun, integral_add hf hg]
  ring

theorem gammaExpectation_congr {n : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Set.Ioi (0 : ℝ), f t = g t) :
    gammaExpectation n f = gammaExpectation n g := by
  unfold gammaExpectation
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Real.exp (-t) * t ^ n * f t =
    Real.exp (-t) * t ^ n * g t
  rw [hfg t ht]

theorem gammaWeightedPowMul_integrableOn (n r : ℕ) (c : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (t ^ r * c))
      (Set.Ioi 0) := by
  have h := (gammaWeightedPow_integrableOn n r).mul_const c
  apply h.congr
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  ring

theorem gammaWeighted_add_integrableOn {n : ℕ} (f g : ℝ → ℝ)
    (hf : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * f t) (Set.Ioi 0))
    (hg : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * g t) (Set.Ioi 0)) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ n * (f t + g t))
      (Set.Ioi 0) := by
  have h := hf.add hg
  apply h.congr
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  change Real.exp (-t) * t ^ n * f t +
      Real.exp (-t) * t ^ n * g t =
    Real.exp (-t) * t ^ n * (f t + g t)
  ring

@[simp] theorem gammaExpectation_one (n : ℕ) :
    gammaExpectation n (fun _ ↦ 1) = 1 := by
  rw [show (fun _ : ℝ ↦ 1) = fun t ↦ t ^ 0 by funext; simp,
    gammaExpectation_pow]
  exact div_self (factorial_cast_ne_zero n)

/-- The displacement from `n` has mean one (the Gamma mean is `n+1`). -/
theorem gammaExpectation_sub_n (n : ℕ) :
    gammaExpectation n (fun t ↦ t - n) = 1 := by
  have hdecomp : (fun t : ℝ ↦ t - n) =
      fun t ↦ t ^ 1 * 1 + t ^ 0 * (-(n : ℝ)) := by
    funext t
    ring
  rw [hdecomp, gammaExpectation_add]
  · rw [gammaExpectation_pow_mul, gammaExpectation_pow_mul]
    simp [Nat.factorial_succ]
    field_simp [factorial_cast_ne_zero n]
    ring
  · exact gammaWeightedPowMul_integrableOn n 1 1
  · exact gammaWeightedPowMul_integrableOn n 0 (-(n : ℝ))

/-- The exact second centered moment about `n`. -/
theorem gammaExpectation_sub_n_sq (n : ℕ) :
    gammaExpectation n (fun t ↦ (t - n) ^ 2) = n + 2 := by
  have hdecomp : (fun t : ℝ ↦ (t - n) ^ 2) =
      fun t ↦ (t ^ 2 * 1 + t ^ 1 * (-2 * (n : ℝ))) +
        t ^ 0 * (n : ℝ) ^ 2 := by
    funext t
    ring
  rw [hdecomp, gammaExpectation_add]
  · rw [gammaExpectation_add]
    · simp_rw [gammaExpectation_pow_mul]
      simp [Nat.factorial_succ]
      field_simp [factorial_cast_ne_zero n]
      ring
    · exact gammaWeightedPowMul_integrableOn n 2 1
    · exact gammaWeightedPowMul_integrableOn n 1 (-2 * (n : ℝ))
  · exact gammaWeighted_add_integrableOn _ _
      (gammaWeightedPowMul_integrableOn n 2 1)
      (gammaWeightedPowMul_integrableOn n 1 (-2 * (n : ℝ)))
  · exact gammaWeightedPowMul_integrableOn n 0 ((n : ℝ) ^ 2)

/-- The exact fourth centered moment used for the truncated Gamma tail. -/
theorem gammaExpectation_sub_n_fourth (n : ℕ) :
    gammaExpectation n (fun t ↦ (t - n) ^ 4) =
      3 * (n : ℝ) ^ 2 + 26 * n + 24 := by
  let f4 : ℝ → ℝ := fun t ↦ t ^ 4 * 1
  let f3 : ℝ → ℝ := fun t ↦ t ^ 3 * (-4 * (n : ℝ))
  let f2 : ℝ → ℝ := fun t ↦ t ^ 2 * (6 * (n : ℝ) ^ 2)
  let f1 : ℝ → ℝ := fun t ↦ t ^ 1 * (-4 * (n : ℝ) ^ 3)
  let f0 : ℝ → ℝ := fun t ↦ t ^ 0 * (n : ℝ) ^ 4
  have hdecomp : (fun t : ℝ ↦ (t - n) ^ 4) =
      fun t ↦ (((f4 t + f3 t) + f2 t) + f1 t) + f0 t := by
    funext t
    simp only [f4, f3, f2, f1, f0]
    ring
  rw [hdecomp]
  rw [gammaExpectation_add]
  · rw [gammaExpectation_add]
    · rw [gammaExpectation_add]
      · rw [gammaExpectation_add]
        · simp only [f4, f3, f2, f1, f0]
          simp_rw [gammaExpectation_pow_mul]
          simp [Nat.factorial_succ]
          field_simp [factorial_cast_ne_zero n]
          ring
        · exact gammaWeightedPowMul_integrableOn n 4 1
        · exact gammaWeightedPowMul_integrableOn n 3 (-4 * (n : ℝ))
      · simpa only [f4, f3] using gammaWeighted_add_integrableOn _ _
          (gammaWeightedPowMul_integrableOn n 4 1)
          (gammaWeightedPowMul_integrableOn n 3 (-4 * (n : ℝ)))
      · exact gammaWeightedPowMul_integrableOn n 2 (6 * (n : ℝ) ^ 2)
    · simpa only [f4, f3, f2] using gammaWeighted_add_integrableOn _ _
        (gammaWeighted_add_integrableOn _ _
          (gammaWeightedPowMul_integrableOn n 4 1)
          (gammaWeightedPowMul_integrableOn n 3 (-4 * (n : ℝ))))
        (gammaWeightedPowMul_integrableOn n 2 (6 * (n : ℝ) ^ 2))
    · exact gammaWeightedPowMul_integrableOn n 1 (-4 * (n : ℝ) ^ 3)
  · simpa only [f4, f3, f2, f1] using gammaWeighted_add_integrableOn _ _
      (gammaWeighted_add_integrableOn _ _
        (gammaWeighted_add_integrableOn _ _
          (gammaWeightedPowMul_integrableOn n 4 1)
          (gammaWeightedPowMul_integrableOn n 3 (-4 * (n : ℝ))))
        (gammaWeightedPowMul_integrableOn n 2 (6 * (n : ℝ) ^ 2)))
      (gammaWeightedPowMul_integrableOn n 1 (-4 * (n : ℝ) ^ 3))
  · exact gammaWeightedPowMul_integrableOn n 0 ((n : ℝ) ^ 4)

end LatinRectangles
