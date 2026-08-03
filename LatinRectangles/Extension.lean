import LatinRectangles.Residual
import Mathlib.Combinatorics.Hall.Finite

/-!
# Every partial Latin rectangle extends

The residual column--symbol graph is regular on both sides.  A direct
double-counting proof verifies Hall's condition, so every rectangle of
height strictly below its order has a next row.  This also supplies the
strict positivity required by every logarithm later in the development.
-/

open scoped BigOperators

namespace LatinRectangles

theorem card_filter_eq_sum_indicator {α : Type*} [Fintype α]
    [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ x ∈ S, indicator (p x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      by_cases hp : p a <;>
        simp [Finset.filter_insert, ha, hp, ih, indicator, Nat.add_comm]

noncomputable def allowedSymbols {k n : ℕ} (R : LatinRectangle k n) (c : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun s ↦ ¬ Used R c s)

noncomputable def allowedColumns {k n : ℕ} (R : LatinRectangle k n) (s : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun c ↦ ¬ Used R c s)

@[simp] theorem mem_allowedSymbols {k n : ℕ} (R : LatinRectangle k n)
    (c s : Fin n) : s ∈ allowedSymbols R c ↔ ¬ Used R c s := by
  simp [allowedSymbols]

@[simp] theorem mem_allowedColumns {k n : ℕ} (R : LatinRectangle k n)
    (c s : Fin n) : c ∈ allowedColumns R s ↔ ¬ Used R c s := by
  simp [allowedColumns]

theorem card_allowedSymbols {k n : ℕ} (R : LatinRectangle k n) (c : Fin n) :
    (allowedSymbols R c).card = n - k := by
  classical
  rw [← unused_symbol_sum R c]
  change (Finset.univ.filter fun s ↦ ¬ Used R c s).card = _
  rw [card_filter_eq_sum_indicator]

theorem card_allowedColumns {k n : ℕ} (R : LatinRectangle k n) (s : Fin n) :
    (allowedColumns R s).card = n - k := by
  classical
  rw [← unused_column_sum R s]
  change (Finset.univ.filter fun c ↦ ¬ Used R c s).card = _
  rw [card_filter_eq_sum_indicator]

/-- Double-count the allowed incidences between a chosen column set and its
symbol neighborhood. -/
theorem allowed_incidence_double_count {k n : ℕ} (R : LatinRectangle k n)
    (S : Finset (Fin n)) :
    ∑ c ∈ S, (allowedSymbols R c).card =
      ∑ s ∈ S.biUnion (allowedSymbols R),
        (S.filter fun c ↦ s ∈ allowedSymbols R c).card := by
  classical
  calc
    (∑ c ∈ S, (allowedSymbols R c).card) =
        ∑ c ∈ S, ∑ s : Fin n, indicator (s ∈ allowedSymbols R c) := by
      apply Finset.sum_congr rfl
      intro c _
      have hfilter :
          Finset.univ.filter (fun s ↦ s ∈ allowedSymbols R c) =
            allowedSymbols R c := by
        ext s
        simp
      conv_lhs => rw [← hfilter]
      exact card_filter_eq_sum_indicator Finset.univ
        (fun s ↦ s ∈ allowedSymbols R c)
    _ = ∑ s : Fin n, ∑ c ∈ S, indicator (s ∈ allowedSymbols R c) := by
      rw [Finset.sum_comm]
    _ = ∑ s ∈ S.biUnion (allowedSymbols R),
        ∑ c ∈ S, indicator (s ∈ allowedSymbols R c) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      simp only [Finset.mem_biUnion, not_exists, not_and] at hs
      apply Finset.sum_eq_zero
      intro c hc
      simp [indicator, hs c hc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (card_filter_eq_sum_indicator S
        (fun c ↦ s ∈ allowedSymbols R c)).symm

/-- Regularity implies Hall's cardinality condition. -/
theorem residual_hall_condition {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) (S : Finset (Fin n)) :
    S.card ≤ (S.biUnion (allowedSymbols R)).card := by
  let d := n - k
  have hd : 0 < d := Nat.sub_pos_of_lt hkn
  have hleft : ∑ c ∈ S, (allowedSymbols R c).card = S.card * d := by
    simp [card_allowedSymbols, d]
  have hright : ∀ s,
      (S.filter fun c ↦ s ∈ allowedSymbols R c).card ≤ d := by
    intro s
    calc
      (S.filter fun c ↦ s ∈ allowedSymbols R c).card ≤
          (allowedColumns R s).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter] at hc
        simpa using hc.2
      _ = d := by rw [card_allowedColumns]
  have hcount : S.card * d ≤ (S.biUnion (allowedSymbols R)).card * d := by
    rw [← hleft, allowed_incidence_double_count]
    calc
      (∑ s ∈ S.biUnion (allowedSymbols R),
          (S.filter fun c ↦ s ∈ allowedSymbols R c).card) ≤
        ∑ _s ∈ S.biUnion (allowedSymbols R), d := by
          gcongr with s
          exact hright s
      _ = (S.biUnion (allowedSymbols R)).card * d := by simp
  exact Nat.le_of_mul_le_mul_right hcount hd

/-- Every Latin rectangle of height below `n` has an admissible next row. -/
theorem extensions_nonempty {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) : Nonempty (Extensions R) := by
  classical
  obtain ⟨f, hf_inj, hf_allowed⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (allowedSymbols R)).mp (residual_hall_condition hkn R)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  refine ⟨⟨p, ?_⟩⟩
  intro i c
  have hf := hf_allowed c
  simp only [mem_allowedSymbols] at hf
  intro heq
  apply hf
  exact ⟨i, by simpa [p] using heq⟩

theorem extensionCount_pos {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) : 0 < extensionCount R := by
  rw [extensionCount, Fintype.card_pos_iff]
  exact extensions_nonempty hkn R

theorem extensionCount_cast_pos {k n : ℕ} (hkn : k < n)
    (R : LatinRectangle k n) : (0 : ℝ) < extensionCount R := by
  exact_mod_cast extensionCount_pos hkn R

end LatinRectangles
