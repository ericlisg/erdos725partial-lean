import LatinRectangles.PermanentDeterminant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The finite hard-core matching polynomial

This is the direct partial-injection model of the matching partition
function used in the cluster expansion.  It complements the
completion-normalized model in `Permanent.lean`: the latter is ideal for the
Gamma identity, while this one makes absolute matching estimates transparent.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The weight of a partial column-to-row injection with domain `S`. -/
noncomputable def partialInjectionWeight {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (f : ↑S → Fin n) : ℝ :=
  ∏ i : ↑S, E (f i) i.1

/-- Direct hard-core matching partition function.  Noninjective functions
have zero weight, so the inner sum is literally a sum over partial
injections without requiring a separate finite type of embeddings. -/
noncomputable def directMatchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
    z ^ S.card * ∑ f : ↑S → Fin n,
      if Function.Injective f then partialInjectionWeight E S f else 0

@[simp] theorem partialInjectionWeight_empty {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ)
    (f : ↑(∅ : Finset (Fin n)) → Fin n) :
    partialInjectionWeight E ∅ f = 1 := by
  simp [partialInjectionWeight]

/-- If injectivity is dropped, the sum over all choices factorizes into a
product of column sums. -/
theorem sum_partialInjectionWeight_abs_all_functions {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    ∑ f : ↑S → Fin n, |partialInjectionWeight E S f| =
      ∏ i : ↑S, ∑ j : Fin n, |E j i.1| := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [partialInjectionWeight, Finset.abs_prod]

theorem sum_partialInjectionWeight_abs_injective_le {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    ∑ f : ↑S → Fin n,
        |if Function.Injective f then partialInjectionWeight E S f else 0| ≤
      ∏ i : ↑S, ∑ j : Fin n, |E j i.1| := by
  rw [← sum_partialInjectionWeight_abs_all_functions]
  apply Finset.sum_le_sum
  intro f _
  by_cases hf : Function.Injective f
  · simp [hf]
  · simp [hf]

theorem sum_partialInjectionWeight_abs_injective_le_pow {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (_hs : 0 ≤ s)
    (S : Finset (Fin n)) :
    ∑ f : ↑S → Fin n,
        |if Function.Injective f then partialInjectionWeight E S f else 0| ≤
      s ^ S.card := by
  calc
    (∑ f : ↑S → Fin n,
        |if Function.Injective f then partialInjectionWeight E S f else 0|) ≤
        ∏ i : ↑S, ∑ j : Fin n, |E j i.1| :=
      sum_partialInjectionWeight_abs_injective_le E S
    _ ≤ ∏ _i : ↑S, s := by
      apply Finset.prod_le_prod
      · intro i _
        positivity
      · intro i _
        exact h.column_l1_le i.1
    _ = s ^ S.card := by simp

/-- The binomial identity in powerset form. -/
theorem sum_powerset_pow (n : ℕ) (a : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, a ^ S.card =
      (1 + a) ^ n := by
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, a ^ S.card) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ _i ∈ S, a) *
            ∏ _i ∈ (Finset.univ : Finset (Fin n)) \ S, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro S _
      simp
    _ = ∏ _i ∈ (Finset.univ : Finset (Fin n)), (a + 1) := by
      rw [Finset.prod_add]
    _ = (1 + a) ^ n := by
      simp [add_comm]

/-- Absolute partition-function bound obtained by ignoring injectivity. -/
theorem abs_directMatchingPartition_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (z : ℝ) :
    |directMatchingPartition E z| ≤ (1 + |z| * s) ^ n := by
  rw [directMatchingPartition]
  calc
    |∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        z ^ S.card * ∑ f : ↑S → Fin n,
          if Function.Injective f then partialInjectionWeight E S f else 0| ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          |z ^ S.card * ∑ f : ↑S → Fin n,
            if Function.Injective f then partialInjectionWeight E S f else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (|z| * s) ^ S.card := by
      apply Finset.sum_le_sum
      intro S hS
      rw [abs_mul, abs_pow]
      calc
        |z| ^ S.card *
            |∑ f : ↑S → Fin n,
              if Function.Injective f then partialInjectionWeight E S f else 0| ≤
            |z| ^ S.card *
              ∑ f : ↑S → Fin n,
                |if Function.Injective f then partialInjectionWeight E S f else 0| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |z| ^ S.card * s ^ S.card := by
          gcongr
          exact sum_partialInjectionWeight_abs_injective_le_pow h hs S
        _ = (|z| * s) ^ S.card := by rw [mul_pow]
    _ = (1 + |z| * s) ^ n := sum_powerset_pow n (|z| * s)

/-- The empty partial matching contributes exactly one. -/
theorem directMatchingPartition_empty_contribution {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    z ^ (∅ : Finset (Fin n)).card *
        (∑ f : ↑(∅ : Finset (Fin n)) → Fin n,
          if Function.Injective f then partialInjectionWeight E ∅ f else 0) = 1 := by
  have hinj : ∀ f : ↑(∅ : Finset (Fin n)) → Fin n,
      Function.Injective f := by
    intro f a b hab
    exact Subsingleton.elim a b
  simp_rw [if_pos (hinj _)]
  simp [partialInjectionWeight]

/-- The centered version used on the lower Gamma tail. -/
theorem abs_directMatchingPartition_sub_one_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (z : ℝ) :
    |directMatchingPartition E z - 1| ≤
      (1 + |z| * s) ^ n - 1 := by
  let P := (Finset.univ : Finset (Fin n)).powerset
  let term : Finset (Fin n) → ℝ := fun S ↦
    z ^ S.card * ∑ f : ↑S → Fin n,
      if Function.Injective f then partialInjectionWeight E S f else 0
  have hempty : (∅ : Finset (Fin n)) ∈ P := by simp [P]
  have htermempty : term ∅ = 1 := by
    simpa only [term] using directMatchingPartition_empty_contribution E z
  have hsplit : directMatchingPartition E z - 1 = ∑ S ∈ P.erase ∅, term S := by
    rw [directMatchingPartition]
    change (∑ S ∈ P, term S) - 1 = ∑ S ∈ P.erase ∅, term S
    rw [← Finset.sum_erase_add _ _ hempty, htermempty]
    ring
  rw [hsplit]
  calc
    |∑ S ∈ P.erase ∅, term S| ≤
        ∑ S ∈ P.erase ∅, |term S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ P.erase ∅, (|z| * s) ^ S.card := by
      apply Finset.sum_le_sum
      intro S hS
      have hSP : S ∈ (Finset.univ : Finset (Fin n)).powerset := by
        exact Finset.mem_of_mem_erase hS
      simp only [term, abs_mul, abs_pow]
      calc
        |z| ^ S.card *
            |∑ f : ↑S → Fin n,
              if Function.Injective f then partialInjectionWeight E S f else 0| ≤
            |z| ^ S.card *
              ∑ f : ↑S → Fin n,
                |if Function.Injective f then partialInjectionWeight E S f else 0| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |z| ^ S.card * s ^ S.card := by
          gcongr
          exact sum_partialInjectionWeight_abs_injective_le_pow h hs S
        _ = (|z| * s) ^ S.card := by rw [mul_pow]
    _ = (1 + |z| * s) ^ n - 1 := by
      have hpowerset := sum_powerset_pow n (|z| * s)
      have hemptyval : (|z| * s) ^ (∅ : Finset (Fin n)).card = 1 := by simp
      rw [← hpowerset]
      simp only [P]
      rw [← Finset.sum_erase_add _ _ (by simp :
        (∅ : Finset (Fin n)) ∈
          (Finset.univ : Finset (Fin n)).powerset), hemptyval]
      ring

end LatinRectangles
