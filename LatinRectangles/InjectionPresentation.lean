import LatinRectangles.MatchingCluster

/-!
# Ordered injections as ordered finite ranges

An injection from `Fin r` into `Fin n` is equivalently an `r`-element
subset of `Fin n` together with an ordering of that subset.  The explicit
equivalence below supplies the exact `r!` normalization for matchings.
-/

namespace LatinRectangles

open scoped BigOperators

abbrev FiniteInjection (A B : Type*) :=
  {f : A → B // Function.Injective f}

abbrev InjectionPresentation (n r : ℕ) :=
  Σ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
    Fin r ≃ ↑S.1

def injectionPresentationToInjection {n r : ℕ} :
    InjectionPresentation n r → FiniteInjection (Fin r) (Fin n) :=
  fun q ↦ ⟨fun i ↦ (q.2 i).1, fun _i _j h ↦
    q.2.injective (Subtype.ext h)⟩

/-- The range subset of a finite injection. -/
def finiteInjectionRange {A B : Type*} [Fintype A] [DecidableEq B]
    (g : FiniteInjection A B) : Finset B :=
  Finset.univ.image g.1

theorem mem_finiteInjectionRange_iff {A B : Type*}
    [Fintype A] [DecidableEq B] (g : FiniteInjection A B) (y : B) :
    y ∈ finiteInjectionRange g ↔ ∃ x : A, g.1 x = y := by
  simp [finiteInjectionRange]

theorem card_finiteInjectionRange {A B : Type*}
    [Fintype A] [DecidableEq B] (g : FiniteInjection A B) :
    (finiteInjectionRange g).card = Fintype.card A := by
  unfold finiteInjectionRange
  rw [Finset.card_image_iff.mpr]
  · simp
  · exact g.2.injOn

/-- An injection is an equivalence onto its finite range. -/
noncomputable def finiteInjectionEquivRange {A B : Type*}
    [Fintype A] [DecidableEq B] (g : FiniteInjection A B) :
    A ≃ ↑(finiteInjectionRange g) where
  toFun x := ⟨g.1 x, (mem_finiteInjectionRange_iff g _).mpr ⟨x, rfl⟩⟩
  invFun y := Classical.choose (mem_finiteInjectionRange_iff g y.1 |>.mp y.2)
  left_inv x := by
    apply g.2
    exact Classical.choose_spec
      (mem_finiteInjectionRange_iff g (g.1 x) |>.mp
        ((mem_finiteInjectionRange_iff g _).mpr ⟨x, rfl⟩))
  right_inv y := by
    apply Subtype.ext
    exact Classical.choose_spec
      (mem_finiteInjectionRange_iff g y.1 |>.mp y.2)

/-- Exact equivalence: an injection is its range together with an ordering
of that range. -/
noncomputable def injectionPresentationEquiv (n r : ℕ) :
    InjectionPresentation n r ≃ FiniteInjection (Fin r) (Fin n) := by
  apply Equiv.ofBijective injectionPresentationToInjection
  constructor
  · rintro ⟨S, e⟩ ⟨T, d⟩ h
    have hSTval : S.1 = T.1 := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
        have hyi : (e i).1 = y := congrArg Subtype.val hi
        have hfun : (e i).1 = (d i).1 := congrFun (congrArg Subtype.val h) i
        rw [← hyi, hfun]
        exact (d i).2
      · intro hy
        obtain ⟨i, hi⟩ := d.surjective ⟨y, hy⟩
        have hyi : (d i).1 = y := congrArg Subtype.val hi
        have hfun : (e i).1 = (d i).1 := congrFun (congrArg Subtype.val h) i
        rw [← hyi, ← hfun]
        exact (e i).2
    have hST : S = T := by
      apply Subtype.ext
      exact hSTval
    subst T
    congr 1
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) i
  · intro g
    let S : Finset (Fin n) := finiteInjectionRange g
    have hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard r := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ S, ?_⟩
      simpa [S] using card_finiteInjectionRange g
    let e : Fin r ≃ ↑S := finiteInjectionEquivRange g
    refine ⟨⟨⟨S, hS⟩, e⟩, ?_⟩
    apply Subtype.ext
    funext i
    rfl

/-- Reindex the domain of a finite injection by an equivalence. -/
noncomputable def finiteInjectionCongrDomain {A B C : Type*}
    (e : A ≃ B) : FiniteInjection A C ≃ FiniteInjection B C where
  toFun f := ⟨fun y ↦ f.1 (e.symm y), f.2.comp e.symm.injective⟩
  invFun g := ⟨fun x ↦ g.1 (e x), g.2.comp e.injective⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    simp
  right_inv g := by
    apply Subtype.ext
    funext y
    simp

/-- Summing over the subtype of injections is the same as inserting the
injectivity indicator into the sum over all functions. -/
theorem sum_finiteInjections_eq_sum_if {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : (A → B) → ℝ) :
    ∑ f : FiniteInjection A B, G f.1 =
      ∑ f : A → B, if Function.Injective f then G f else 0 := by
  classical
  rw [show (∑ f : A → B,
      if Function.Injective f then G f else 0) =
      ∑ f ∈ (Finset.univ : Finset (A → B)) with
        Function.Injective f, G f by
      rw [Finset.sum_filter]]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

set_option maxHeartbeats 800000 in
theorem orderedMatchingSum_eq_sum_finiteInjections {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    orderedMatchingSum (r := r) E =
      ∑ f : FiniteInjection (Fin r) (Fin n),
        ∑ g : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f.1 i) (g.1 i) := by
  classical
  unfold orderedMatchingSum
  symm
  calc
    (∑ f : FiniteInjection (Fin r) (Fin n),
        ∑ g : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f.1 i) (g.1 i)) =
      ∑ f : Fin r → Fin n, if Function.Injective f then
        ∑ g : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f i) (g.1 i) else 0 :=
      sum_finiteInjections_eq_sum_if
        (A := Fin r) (B := Fin n)
        (fun f : Fin r → Fin n ↦
          ∑ g : FiniteInjection (Fin r) (Fin n),
            ∏ i, E (f i) (g.1 i))
    _ = ∑ f : Fin r → Fin n,
        ∑ g : Fin r → Fin n,
          if Function.Injective f ∧ Function.Injective g then
            ∏ i, E (f i) (g i) else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      by_cases hfinj : Function.Injective f
      · rw [if_pos hfinj]
        calc
          (∑ g : FiniteInjection (Fin r) (Fin n),
              ∏ i, E (f i) (g.1 i)) =
            ∑ g : Fin r → Fin n, if Function.Injective g then
              ∏ i, E (f i) (g i) else 0 :=
            sum_finiteInjections_eq_sum_if
              (A := Fin r) (B := Fin n)
              (fun g : Fin r → Fin n ↦ ∏ i, E (f i) (g i))
          _ = ∑ g : Fin r → Fin n,
              if Function.Injective f ∧ Function.Injective g then
                ∏ i, E (f i) (g i) else 0 := by
            apply Finset.sum_congr rfl
            intro g hg
            by_cases hginj : Function.Injective g
            · rw [if_pos hginj, if_pos ⟨hfinj, hginj⟩]
            · rw [if_neg hginj, if_neg (fun h ↦ hginj h.2)]
      · rw [if_neg hfinj]
        symm
        apply Finset.sum_eq_zero
        intro g hg
        rw [if_neg (fun h ↦ hfinj h.1)]

theorem matchingSubsetCoefficient_eq_sum_finiteInjections {n r : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    matchingSubsetCoefficient E r =
      ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
        ∑ f : FiniteInjection ↑S.1 (Fin n),
          ∏ i : ↑S.1, E (f.1 i) i.1 := by
  classical
  unfold matchingSubsetCoefficient partialInjectionWeight
  rw [show (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ∑ f : ↑S → Fin n,
        if Function.Injective f then ∏ i : ↑S, E (f i) i.1 else 0) =
      ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
        ∑ f : ↑S.1 → Fin n,
          if Function.Injective f then
            ∏ i : ↑S.1, E (f i) i.1 else 0 by
    rw [Finset.sum_subtype
      ((Finset.univ : Finset (Fin n)).powersetCard r)
      (fun _ ↦ Iff.rfl)]]
  apply Finset.sum_congr rfl
  intro S hS
  exact (sum_finiteInjections_eq_sum_if
    (fun f : ↑S.1 → Fin n ↦ ∏ i : ↑S.1, E (f i) i.1)).symm

/-- Exact factorial normalization between ordered matchings and matchings
presented by their column subset. -/
theorem orderedMatchingSum_eq_factorial_mul_matchingSubsetCoefficient
    {n r : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    orderedMatchingSum (r := r) E =
      (r.factorial : ℝ) * matchingSubsetCoefficient E r := by
  classical
  rw [orderedMatchingSum_eq_sum_finiteInjections]
  calc
    (∑ f : FiniteInjection (Fin r) (Fin n),
        ∑ g : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f.1 i) (g.1 i)) =
      ∑ g : FiniteInjection (Fin r) (Fin n),
        ∑ f : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f.1 i) (g.1 i) := Finset.sum_comm
    _ =
      ∑ q : InjectionPresentation n r,
        ∑ f : FiniteInjection (Fin r) (Fin n),
          ∏ i, E (f.1 i) (q.2 i).1 := by
      symm
      apply Fintype.sum_equiv (injectionPresentationEquiv n r)
      intro q
      rfl
    _ = ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
        ∑ e : Fin r ≃ ↑S.1,
          ∑ f : FiniteInjection (Fin r) (Fin n),
            ∏ i, E (f.1 i) (e i).1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
        ∑ e : Fin r ≃ ↑S.1,
          ∑ h : FiniteInjection ↑S.1 (Fin n),
            ∏ y : ↑S.1, E (h.1 y) y.1 := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro e he
      apply Fintype.sum_equiv (finiteInjectionCongrDomain e)
      intro f
      apply Fintype.prod_equiv e
      intro i
      simp [finiteInjectionCongrDomain]
    _ = ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
        (r.factorial : ℝ) *
          ∑ h : FiniteInjection ↑S.1 (Fin n),
            ∏ y : ↑S.1, E (h.1 y) y.1 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_const, Finset.card_univ]
      have hSCard : S.1.card = r := (Finset.mem_powersetCard.mp S.2).2
      let e₀ : Fin r ≃ ↑S.1 := Fintype.equivOfCardEq (by simp [hSCard])
      have hcard : Fintype.card (Fin r ≃ ↑S.1) = r.factorial := by
        rw [Fintype.card_equiv e₀]
        simp
      rw [hcard]
      simp
    _ = (r.factorial : ℝ) *
        ∑ S : ↑((Finset.univ : Finset (Fin n)).powersetCard r),
          ∑ h : FiniteInjection ↑S.1 (Fin n),
            ∏ y : ↑S.1, E (h.1 y) y.1 := by
      rw [Finset.mul_sum]
    _ = (r.factorial : ℝ) * matchingSubsetCoefficient E r := by
      rw [matchingSubsetCoefficient_eq_sum_finiteInjections]

end LatinRectangles
