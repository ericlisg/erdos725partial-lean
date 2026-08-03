import LatinRectangles.HardCore
import Mathlib.Data.Fintype.Sum

/-!
# Partial permutations and their completions

An injection on a subset of a finite set extends to a permutation.  More
precisely, its extensions are parametrized by bijections between the two
complements.  This finite equivalence is the bookkeeping bridge between the
direct matching polynomial and its completion-normalized presentation.
-/

namespace LatinRectangles

abbrev PartialInjection (n : ℕ) (S : Finset (Fin n)) :=
  {f : ↑S → Fin n // Function.Injective f}

abbrev DomainComplement {n : ℕ} (S : Finset (Fin n)) :=
  {x : Fin n // x ∉ S}

abbrev RangeComplement {n : ℕ} {S : Finset (Fin n)}
    (f : PartialInjection n S) :=
  {y : Fin n // y ∉ Set.range f.1}

noncomputable def partialInjectionEquivRange {n : ℕ} {S : Finset (Fin n)}
    (f : PartialInjection n S) :
    ↑S ≃ {y : Fin n // y ∈ Set.range f.1} :=
  Equiv.ofInjective f.1 f.2

/-- Complete `f` by an arbitrary bijection of the complements. -/
noncomputable def extendPartialInjection {n : ℕ} {S : Finset (Fin n)}
    (f : PartialInjection n S)
    (e : DomainComplement S ≃ RangeComplement f) :
    Equiv.Perm (Fin n) :=
  (Equiv.sumCompl (fun x : Fin n ↦ x ∈ S)).symm |>.trans
    ((Equiv.sumCongr (partialInjectionEquivRange f) e).trans
      (Equiv.sumCompl (fun y : Fin n ↦ y ∈ Set.range f.1)))

@[simp] theorem extendPartialInjection_apply_mem {n : ℕ}
    {S : Finset (Fin n)} (f : PartialInjection n S)
    (e : DomainComplement S ≃ RangeComplement f) (i : ↑S) :
    extendPartialInjection f e i.1 = f.1 i := by
  simp [extendPartialInjection, partialInjectionEquivRange]

@[simp] theorem extendPartialInjection_apply_not_mem {n : ℕ}
    {S : Finset (Fin n)} (f : PartialInjection n S)
    (e : DomainComplement S ≃ RangeComplement f)
    (x : DomainComplement S) :
    extendPartialInjection f e x.1 = (e x).1 := by
  simp [extendPartialInjection]

/-- Restrict a permutation to `S`. -/
def restrictPermutation {n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : PartialInjection n S :=
  ⟨fun i ↦ σ i.1, fun _ _ h ↦ Subtype.ext (σ.injective h)⟩

@[simp] theorem restrictPermutation_apply {n : ℕ}
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (i : ↑S) :
    (restrictPermutation S σ).1 i = σ i.1 := rfl

/-- A permutation restricts to a bijection between the complements of its
partial domain and range. -/
def permutationComplementEquiv {n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    DomainComplement S ≃ RangeComplement (restrictPermutation S σ) where
  toFun x := ⟨σ x.1, by
    rintro ⟨i, hi⟩
    have hxi : x.1 = i.1 := σ.injective hi.symm
    exact x.2 (hxi.symm ▸ i.2)⟩
  invFun y := ⟨σ.symm y.1, by
    intro hmem
    apply y.2
    refine ⟨⟨σ.symm y.1, hmem⟩, ?_⟩
    simp⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

@[simp] theorem permutationComplementEquiv_apply {n : ℕ}
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (x : DomainComplement S) :
    (permutationComplementEquiv S σ x).1 = σ x.1 := rfl

/-- A permutation is recovered exactly from its restriction and complement
bijection. -/
theorem extend_restrictPermutation {n : ℕ} (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    extendPartialInjection (restrictPermutation S σ)
      (permutationComplementEquiv S σ) = σ := by
  ext x
  by_cases hx : x ∈ S
  · let i : ↑S := ⟨x, hx⟩
    have hh := extendPartialInjection_apply_mem (restrictPermutation S σ)
      (permutationComplementEquiv S σ) i
    exact congrArg Fin.val hh
  · let y : DomainComplement S := ⟨x, hx⟩
    have hh := extendPartialInjection_apply_not_mem (restrictPermutation S σ)
      (permutationComplementEquiv S σ) y
    exact congrArg Fin.val hh

theorem restrict_extendPartialInjection {n : ℕ} {S : Finset (Fin n)}
    (f : PartialInjection n S)
    (e : DomainComplement S ≃ RangeComplement f) :
    restrictPermutation S (extendPartialInjection f e) = f := by
  apply Subtype.ext
  funext i
  exact extendPartialInjection_apply_mem f e i

/-- Every partial injection has at least one complement completion. -/
theorem partialInjection_completion_nonempty {n : ℕ}
    {S : Finset (Fin n)} (f : PartialInjection n S) :
    Nonempty (DomainComplement S ≃ RangeComplement f) := by
  classical
  let ftotal : Fin n → Fin n := fun x ↦
    if hx : x ∈ S then f.1 ⟨x, hx⟩ else x
  have hinj : Set.InjOn ftotal S := by
    intro x hx y hy hxy
    have hxF : x ∈ S := hx
    have hyF : y ∈ S := hy
    let ix : ↑S := ⟨x, hxF⟩
    let iy : ↑S := ⟨y, hyF⟩
    have hxy' : f.1 ix = f.1 iy := by
      simpa only [ftotal, dif_pos hxF, dif_pos hyF, ix, iy] using hxy
    exact congrArg Subtype.val (f.2 hxy')
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin n)))
    (s := S) (f := ftotal) (by simp) (by simp) hinj
  let eu : ↑(Finset.univ : Finset (Fin n)) ≃ Fin n := {
    toFun x := x.1
    invFun x := ⟨x, Finset.mem_univ x⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let σ : Equiv.Perm (Fin n) := g.trans eu
  have hagree : ∀ i : ↑S, σ i.1 = f.1 i := by
    intro i
    change (g i.1).1 = f.1 i
    rw [hg i.1 i.2]
    simp only [ftotal, dif_pos i.2]
  have hr : restrictPermutation S σ = f := by
    apply Subtype.ext
    funext i
    exact hagree i
  rw [← hr]
  exact ⟨permutationComplementEquiv S σ⟩

/-- There are exactly `(n-|S|)!` ways to complete a fixed partial
injection. -/
theorem card_partialInjection_completions {n : ℕ}
    {S : Finset (Fin n)} (f : PartialInjection n S) :
    Fintype.card (DomainComplement S ≃ RangeComplement f) =
      (n - S.card).factorial := by
  let e := Classical.choice (partialInjection_completion_nonempty f)
  rw [Fintype.card_equiv e]
  simp [DomainComplement]

/-- The exact sigma-type parametrization of all permutations by a partial
injection and a complement bijection. -/
noncomputable def partialInjectionCompletionEquiv (n : ℕ) (S : Finset (Fin n)) :
    (Σ f : PartialInjection n S, DomainComplement S ≃ RangeComplement f) ≃
      Equiv.Perm (Fin n) := by
  let F : (Σ f : PartialInjection n S,
      DomainComplement S ≃ RangeComplement f) → Equiv.Perm (Fin n) :=
    fun p ↦ extendPartialInjection p.1 p.2
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨f, e⟩ ⟨g, d⟩ hfg
    have hfirst : f = g := by
      apply Subtype.ext
      funext i
      have happ := DFunLike.congr_fun hfg i.1
      simpa only [F, extendPartialInjection_apply_mem] using happ
    subst g
    congr 1
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have happ := DFunLike.congr_fun hfg x.1
    simpa only [F, extendPartialInjection_apply_not_mem] using happ
  · intro σ
    refine ⟨⟨restrictPermutation S σ,
      permutationComplementEquiv S σ⟩, ?_⟩
    exact extend_restrictPermutation S σ

/-- Weighted double counting of restrictions of permutations. -/
theorem sum_permutations_by_partialInjection {n : ℕ}
    (S : Finset (Fin n)) (G : PartialInjection n S → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), G (restrictPermutation S σ) =
      ((n - S.card).factorial : ℝ) * ∑ f : PartialInjection n S, G f := by
  classical
  let e := partialInjectionCompletionEquiv n S
  calc
    (∑ σ : Equiv.Perm (Fin n), G (restrictPermutation S σ)) =
        ∑ p : (Σ f : PartialInjection n S,
          DomainComplement S ≃ RangeComplement f), G p.1 := by
      symm
      apply Fintype.sum_equiv e
      intro p
      change G p.1 = G (restrictPermutation S
        (extendPartialInjection p.1 p.2))
      rw [restrict_extendPartialInjection]
    _ = ∑ f : PartialInjection n S,
        ∑ _c : DomainComplement S ≃ RangeComplement f, G f := by
      rw [Fintype.sum_sigma]
    _ = ∑ f : PartialInjection n S,
        ((n - S.card).factorial : ℝ) * G f := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_const, Finset.card_univ,
        card_partialInjection_completions]
      simp
    _ = ((n - S.card).factorial : ℝ) *
        ∑ f : PartialInjection n S, G f := by
      rw [Finset.mul_sum]

/-- Summing over the subtype of injective functions equals inserting an
injectivity indicator in the sum over all functions. -/
theorem sum_partialInjections_eq_sum_if {n : ℕ}
    (S : Finset (Fin n)) (G : (↑S → Fin n) → ℝ) :
    ∑ f : PartialInjection n S, G f.1 =
      ∑ f : ↑S → Fin n, if Function.Injective f then G f else 0 := by
  classical
  rw [show (∑ f : ↑S → Fin n,
      if Function.Injective f then G f else 0) =
      ∑ f ∈ (Finset.univ : Finset (↑S → Fin n)) with
        Function.Injective f, G f by
      rw [Finset.sum_filter]]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

theorem partialInjectionWeight_restrictPermutation {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    partialInjectionWeight E S (restrictPermutation S σ).1 =
      ∏ i ∈ S, E (σ i) i := by
  change (∏ i : ↑S, E (σ i.1) i.1) = ∏ i ∈ S, E (σ i) i
  exact Finset.prod_coe_sort S (fun i ↦ E (σ i) i)

/-- Fixed-domain completion cancellation: division by `(n-|S|)!`
turns the permutation sum into the direct partial-injection sum. -/
theorem sum_permutation_product_div_factorial {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ S, E (σ i) i) /
        ((n - S.card).factorial : ℝ) =
      ∑ f : ↑S → Fin n,
        if Function.Injective f then partialInjectionWeight E S f else 0 := by
  classical
  let G : PartialInjection n S → ℝ :=
    fun f ↦ partialInjectionWeight E S f.1
  have hsum := sum_permutations_by_partialInjection S G
  simp only [G, partialInjectionWeight_restrictPermutation] at hsum
  rw [← sum_partialInjections_eq_sum_if]
  rw [hsum]
  have hfac : (((n - S.card).factorial : ℕ) : ℝ) ≠ 0 :=
    factorial_cast_ne_zero (n - S.card)
  field_simp [hfac]

/-- The direct hard-core and completion-normalized partition functions are
exactly identical. -/
theorem directMatchingPartition_eq_matchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    directMatchingPartition E z = matchingPartition E z := by
  classical
  rw [directMatchingPartition, matchingPartition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  calc
    z ^ S.card * (∑ f : ↑S → Fin n,
        if Function.Injective f then partialInjectionWeight E S f else 0) =
        z ^ S.card *
          ((∑ σ : Equiv.Perm (Fin n), ∏ i ∈ S, E (σ i) i) /
            ((n - S.card).factorial : ℝ)) := by
      rw [sum_permutation_product_div_factorial]
    _ = ∑ σ : Equiv.Perm (Fin n),
        (z ^ S.card * ∏ i ∈ S, E (σ i) i) /
          ((n - S.card).factorial : ℝ) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring

theorem matchingPartition_eq_directMatchingPartition {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :
    matchingPartition E z = directMatchingPartition E z :=
  (directMatchingPartition_eq_matchingPartition E z).symm

/-- Absolute matching bound in the completion-normalized presentation used
by the Gamma identity. -/
theorem abs_matchingPartition_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (z : ℝ) :
    |matchingPartition E z| ≤ (1 + |z| * s) ^ n := by
  rw [matchingPartition_eq_directMatchingPartition]
  exact abs_directMatchingPartition_le h hs z

/-- The lower-tail estimate for the Gamma argument, now stated for the
completion-normalized partition function itself. -/
theorem abs_matchingPartition_sub_one_le {n : ℕ}
    {E : Matrix (Fin n) (Fin n) ℝ} {s C₀ : ℝ}
    (h : SmallLineNormConditions E s C₀) (hs : 0 ≤ s) (z : ℝ) :
    |matchingPartition E z - 1| ≤
      (1 + |z| * s) ^ n - 1 := by
  rw [matchingPartition_eq_directMatchingPartition]
  exact abs_directMatchingPartition_sub_one_le h hs z

end LatinRectangles
