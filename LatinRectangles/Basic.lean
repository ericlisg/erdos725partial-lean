import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic

/-!
# Latin rectangles: finite definitions

The paper regards a labelled ordered `k x n` Latin rectangle as an ordered
family of `k` pointwise-disjoint permutations of `Fin n`.  We use that
equivalent definition directly.  Thus every row is definitionally a
permutation and the remaining field is exactly column injectivity.
-/

open scoped BigOperators

namespace LatinRectangles

/-- A row of order `n` is a permutation of the `n` symbols. -/
abbrev Row (n : ℕ) := Equiv.Perm (Fin n)

/-- Two rows are compatible when they never use the same symbol in the same
column. -/
def Compatible {n : ℕ} (p q : Row n) : Prop :=
  ∀ c, p c ≠ q c

theorem compatible_symmetric {n : ℕ} {p q : Row n} :
    Compatible p q ↔ Compatible q p := by
  constructor <;> intro h c hc <;> exact h c hc.symm

/-- An ordered, labelled `k x n` Latin rectangle. -/
structure LatinRectangle (k n : ℕ) where
  row : Fin k → Row n
  compatible : ∀ i j, i ≠ j → Compatible (row i) (row j)

theorem LatinRectangle.ext {k n : ℕ} {R S : LatinRectangle k n}
    (h : R.row = S.row) : R = S := by
  cases R with
  | mk r hr =>
      cases S with
      | mk s hs =>
          dsimp only at h
          subst s
          rfl

instance (k n : ℕ) : Finite (LatinRectangle k n) := by
  let encode : LatinRectangle k n → (Fin k → Row n) := LatinRectangle.row
  exact Finite.of_injective encode (fun _ _ h ↦ LatinRectangle.ext h)

noncomputable instance (k n : ℕ) : Fintype (LatinRectangle k n) :=
  Fintype.ofFinite _

/-- The number `L_{k,n}` of ordered, labelled `k x n` Latin rectangles. -/
noncomputable def rectangleCount (k n : ℕ) : ℕ :=
  Fintype.card (LatinRectangle k n)

/-- The empty Latin rectangle. -/
def empty (n : ℕ) : LatinRectangle 0 n where
  row := Fin.elim0
  compatible i := Fin.elim0 i

theorem latinRectangle_zero_unique (n : ℕ) :
    ∀ R : LatinRectangle 0 n, R = empty n := by
  intro R
  apply LatinRectangle.ext
  funext i
  exact Fin.elim0 i

theorem rectangleCount_zero (n : ℕ) : rectangleCount 0 n = 1 := by
  classical
  rw [rectangleCount, Fintype.card_eq_one_iff]
  exact ⟨empty n, latinRectangle_zero_unique n⟩

/-- A row may be appended to `R` precisely when it is compatible with each
existing row. -/
def CanAppend {k n : ℕ} (R : LatinRectangle k n) (p : Row n) : Prop :=
  ∀ i, Compatible (R.row i) p

/-- The finite type of rows that can be appended to a given rectangle. -/
def Extensions {k n : ℕ} (R : LatinRectangle k n) :=
  {p : Row n // CanAppend R p}

instance {k n : ℕ} (R : LatinRectangle k n) : Finite (Extensions R) :=
  by
    classical
    unfold Extensions
    infer_instance

noncomputable instance {k n : ℕ} (R : LatinRectangle k n) :
    Fintype (Extensions R) := Fintype.ofFinite _

/-- The number of possible next rows. -/
noncomputable def extensionCount {k n : ℕ} (R : LatinRectangle k n) : ℕ :=
  Fintype.card (Extensions R)

/-- Append an admissible row as the new last row. -/
def append {k n : ℕ} (R : LatinRectangle k n) (p : Extensions R) :
    LatinRectangle (k + 1) n where
  row := Fin.lastCases p.1 R.row
  compatible := by
    intro i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · intro j
      refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun b _ ↦ ?_) j
      simpa using compatible_symmetric.mpr (p.2 b)
    · intro j
      refine Fin.lastCases (fun _ ↦ ?_) (fun b h ↦ ?_) j
      · simpa using p.2 a
      · simpa using R.compatible a b (by
          intro hab
          apply h
          simp [hab])

/-- Delete the final row of a nonempty Latin rectangle. -/
def dropLast {k n : ℕ} (R : LatinRectangle (k + 1) n) :
    LatinRectangle k n where
  row i := R.row i.castSucc
  compatible i j hij := R.compatible i.castSucc j.castSucc (by
    intro h
    apply hij
    exact Fin.castSucc_injective k h)

/-- The final row, viewed as an admissible extension of `dropLast R`. -/
def lastExtension {k n : ℕ} (R : LatinRectangle (k + 1) n) :
    Extensions (dropLast R) :=
  ⟨R.row (Fin.last k), fun i ↦ R.compatible i.castSucc (Fin.last k) (by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega)⟩

@[simp] theorem dropLast_append {k n : ℕ} (R : LatinRectangle k n)
    (p : Extensions R) : dropLast (append R p) = R := by
  apply LatinRectangle.ext
  funext i
  simp [dropLast, append]

@[simp] theorem lastExtension_append_value {k n : ℕ}
    (R : LatinRectangle k n) (p : Extensions R) :
    (lastExtension (append R p)).1 = p.1 := by
  simp [lastExtension, append]

@[simp] theorem append_dropLast_lastExtension {k n : ℕ}
    (R : LatinRectangle (k + 1) n) :
    append (dropLast R) (lastExtension R) = R := by
  apply LatinRectangle.ext
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [append, dropLast, lastExtension]

/-- Splitting off the final row is a bijection between nonempty rectangles
and an earlier rectangle together with one of its admissible extensions. -/
def appendEquiv (k n : ℕ) :
    (Σ R : LatinRectangle k n, Extensions R) ≃ LatinRectangle (k + 1) n where
  toFun Rp := append Rp.1 Rp.2
  invFun R := ⟨dropLast R, lastExtension R⟩
  left_inv Rp := by
    rcases Rp with ⟨R, p⟩
    apply Sigma.ext (dropLast_append R p)
    apply (Subtype.heq_iff_coe_eq (by
      intro q
      change CanAppend (dropLast (append R p)) q ↔ CanAppend R q
      rw [dropLast_append])).2
    exact lastExtension_append_value R p
  right_inv := append_dropLast_lastExtension

/-- Exact extension recurrence before division: the number of `(k+1)`-row
rectangles is the sum, over all `k`-row rectangles, of their numbers of
admissible next rows. -/
theorem rectangleCount_succ (k n : ℕ) :
    rectangleCount (k + 1) n =
      ∑ R : LatinRectangle k n, extensionCount R := by
  rw [rectangleCount]
  calc
    Fintype.card (LatinRectangle (k + 1) n) =
        Fintype.card (Σ R : LatinRectangle k n, Extensions R) :=
      (Fintype.card_congr (appendEquiv k n)).symm
    _ = ∑ R : LatinRectangle k n, Fintype.card (Extensions R) :=
      Fintype.card_sigma
    _ = ∑ R : LatinRectangle k n, extensionCount R := by
      rfl

/-- Every permutation is an extension of the empty rectangle. -/
def emptyExtensionsEquiv (n : ℕ) : Extensions (empty n) ≃ Row n where
  toFun p := p.1
  invFun p := ⟨p, fun i ↦ Fin.elim0 i⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl

theorem extensionCount_empty (n : ℕ) :
    extensionCount (empty n) = n.factorial := by
  rw [extensionCount]
  calc
    Fintype.card (Extensions (empty n)) = Fintype.card (Row n) :=
      Fintype.card_congr (emptyExtensionsEquiv n)
    _ = n.factorial := by simp [Fintype.card_perm]

/-- A one-row rectangle is just a permutation. -/
def oneRectangleEquiv (n : ℕ) : LatinRectangle 1 n ≃ Row n where
  toFun R := R.row 0
  invFun p :=
    { row := fun _ ↦ p
      compatible := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  left_inv R := by
    apply LatinRectangle.ext
    funext i
    exact congrArg R.row (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem rectangleCount_one (n : ℕ) : rectangleCount 1 n = n.factorial := by
  rw [rectangleCount]
  calc
    Fintype.card (LatinRectangle 1 n) = Fintype.card (Row n) :=
      Fintype.card_congr (oneRectangleEquiv n)
    _ = n.factorial := by simp [Fintype.card_perm]

/-- The first `k` cyclic shifts give a canonical Latin rectangle whenever
`k ≤ n`. -/
def cyclicLatinRectangle {k n : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    LatinRectangle k n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ ZMod n := ZMod.finEquiv n
  exact
    { row := fun i ↦ e.trans
          ((Equiv.addRight (e (Fin.castLE hkn i))).trans e.symm)
      compatible := by
        intro i j hij c heq
        apply_fun e at heq
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at heq
        have hshift : e (Fin.castLE hkn i) = e (Fin.castLE hkn j) :=
          add_left_cancel heq
        have hembed : Fin.castLE hkn i = Fin.castLE hkn j :=
          e.injective hshift
        exact hij ((Fin.castLE_injective hkn) hembed) }

/-- In particular, the finite ensemble of `k × n` Latin rectangles is
nonempty throughout its natural range. -/
theorem rectangleCount_pos_of_le {k n : ℕ} (hkn : k ≤ n) :
    0 < rectangleCount k n := by
  by_cases hn : n = 0
  · subst n
    have hk : k = 0 := by omega
    subst k
    simp [rectangleCount_zero]
  · rw [rectangleCount, Fintype.card_pos_iff]
    exact ⟨cyclicLatinRectangle hkn (Nat.pos_of_ne_zero hn)⟩

/-- Uniform finite average over all labelled Latin rectangles. -/
noncomputable def rectangleAverage {k n : ℕ}
    (f : LatinRectangle k n → ℝ) : ℝ :=
  (∑ R : LatinRectangle k n, f R) / (rectangleCount k n : ℝ)

theorem rectangleAverage_nonneg {k n : ℕ}
    (f : LatinRectangle k n → ℝ) (hf : ∀ R, 0 ≤ f R) :
    0 ≤ rectangleAverage f := by
  rw [rectangleAverage]
  exact div_nonneg (Finset.sum_nonneg fun R _ ↦ hf R) (by positivity)

theorem rectangleAverage_const {k n : ℕ} (hkn : k ≤ n) (c : ℝ) :
    rectangleAverage (fun _R : LatinRectangle k n ↦ c) = c := by
  have hcountNat := rectangleCount_pos_of_le hkn
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by exact_mod_cast hcountNat.ne'
  rw [rectangleAverage, Finset.sum_const, nsmul_eq_mul]
  change (rectangleCount k n : ℝ) * c / rectangleCount k n = c
  field_simp [hcount]

/-- Exact recurrence in the uniform-average notation used in the paper. -/
theorem rectangleCount_succ_ratio (k n : ℕ) (hkn : k ≤ n) :
    (rectangleCount (k + 1) n : ℝ) / rectangleCount k n =
      rectangleAverage (fun R : LatinRectangle k n ↦ (extensionCount R : ℝ)) := by
  have hcountNat := rectangleCount_pos_of_le hkn
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by exact_mod_cast hcountNat.ne'
  rw [rectangleAverage]
  have hrec := congrArg (fun z : ℕ ↦ (z : ℝ)) (rectangleCount_succ k n)
  push_cast at hrec
  rw [hrec]

/-- A column--symbol pair has already been used by a rectangle. -/
def Used {k n : ℕ} (R : LatinRectangle k n) (c s : Fin n) : Prop :=
  ∃ i, R.row i c = s

/-- The `ℕ`-valued indicator of a proposition. -/
noncomputable def indicator (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

theorem indicator_eq_one_iff (P : Prop) : indicator P = 1 ↔ P := by
  classical
  simp [indicator]

theorem indicator_eq_zero_iff (P : Prop) : indicator P = 0 ↔ ¬ P := by
  classical
  simp [indicator]

/-- The residual zero--one matrix.  Its row index is the symbol and its
column index is the array column, matching `Matrix.permanent`'s convention. -/
noncomputable def residualMatrix {k n : ℕ} (R : LatinRectangle k n) :
    Matrix (Fin n) (Fin n) ℕ :=
  fun s c ↦ indicator (¬ Used R c s)

theorem residualMatrix_apply_eq_one_iff {k n : ℕ}
    (R : LatinRectangle k n) (s c : Fin n) :
    residualMatrix R s c = 1 ↔ ¬ Used R c s := by
  classical
  simp [residualMatrix, indicator_eq_one_iff]

theorem canAppend_iff_not_used {k n : ℕ} (R : LatinRectangle k n)
    (p : Row n) :
    CanAppend R p ↔ ∀ c, ¬ Used R c (p c) := by
  simp only [CanAppend, Compatible, Used, not_exists]
  constructor
  · intro h c i
    exact h i c
  · intro h i c
    exact h c i

theorem residual_product {k n : ℕ} (R : LatinRectangle k n)
    (p : Row n) :
    (∏ c, residualMatrix R (p c) c) = indicator (CanAppend R p) := by
  classical
  by_cases hp : CanAppend R p
  · rw [(indicator_eq_one_iff _).2 hp]
    apply Fintype.prod_eq_one
    intro c
    exact (residualMatrix_apply_eq_one_iff R (p c) c).2
      ((canAppend_iff_not_used R p).1 hp c)
  · rw [(indicator_eq_zero_iff _).2 hp]
    have hnot : ¬ ∀ c, ¬ Used R c (p c) := by
      exact mt (canAppend_iff_not_used R p).2 hp
    push_neg at hnot
    obtain ⟨c, hc⟩ := hnot
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    exact (indicator_eq_zero_iff _).2 (not_not_intro hc)

theorem sum_indicator_eq_card {α : Type*} [Fintype α] (P : α → Prop)
    [Fintype {x // P x}] :
    ∑ x, indicator (P x) = Fintype.card {x // P x} := by
  classical
  rw [Fintype.card_subtype P]
  exact Finset.sum_boole (R := ℕ) P Finset.univ

/-- The paper's extension identity `X(R) = per(A)` as an exact equality in
`ℕ`. -/
theorem extensionCount_eq_permanent {k n : ℕ} (R : LatinRectangle k n) :
    extensionCount R = Matrix.permanent (residualMatrix R) := by
  classical
  rw [Matrix.permanent]
  simp_rw [residual_product]
  calc
    extensionCount R = Fintype.card {p : Row n // CanAppend R p} := by
      apply Fintype.card_congr
      exact Equiv.refl _
    _ = ∑ p, indicator (CanAppend R p) :=
      (sum_indicator_eq_card (CanAppend R)).symm

end LatinRectangles
