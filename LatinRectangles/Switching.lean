import LatinRectangles.Spectral
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two-column switching infrastructure

This file formalizes the exact finite correspondences and path-start count used
by the two-column switching argument in Section 6 of the paper.
-/

open scoped BigOperators

namespace LatinRectangles

/-- Symbols used in the specified column. -/
def UsedAt {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :=
  {s : Fin n // Used R a s}

noncomputable instance {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :
    Fintype (UsedAt R a) := by
  letI : Finite (UsedAt R a) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  exact Fintype.ofFinite _

/-- Rows identify the used symbols in any fixed column. -/
noncomputable def rowToUsedEquiv {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) : Fin k ≃ UsedAt R a := by
  simpa only [UsedAt, Used] using
    Equiv.ofInjective (fun i ↦ R.row i a) (rowAtColumn_injective R a)

/-- The row-wise bijection between the used symbol sets of two columns. -/
noncomputable def twoColumnEquiv {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) : UsedAt R a ≃ UsedAt R h :=
  (rowToUsedEquiv R a).symm.trans (rowToUsedEquiv R h)

theorem twoColumnEquiv_apply {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (s : UsedAt R a) :
    (twoColumnEquiv R a h s).1 =
      R.row ((rowToUsedEquiv R a).symm s) h := by
  rfl

/-- The number of directed-path starts from column `a` toward column `h`. -/
noncomputable def pathStartCount {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) : ℕ :=
  ∑ s, indicator (Used R a s ∧ ¬ Used R h s)

/-- The total number of path starts anchored at `a`, over all other columns. -/
noncomputable def anchoredPathCount {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) : ℕ :=
  ∑ h ∈ Finset.univ.erase a, pathStartCount R a h

/-- Exact anchored path count: there are `k(n-k)` starts. -/
theorem anchoredPathCount_eq {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) : anchoredPathCount R a = k * (n - k) := by
  classical
  simp only [anchoredPathCount, pathStartCount]
  rw [Finset.sum_comm]
  calc
    (∑ s, ∑ h ∈ Finset.univ.erase a,
        indicator (Used R a s ∧ ¬ Used R h s)) =
        ∑ s, indicator (Used R a s) * (n - k) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : Used R a s
      · have ha0 : indicator (¬ Used R a s) = 0 :=
          (indicator_eq_zero_iff _).2 (fun hnot ↦ hnot hs)
        have herase := Finset.sum_erase_add
          (s := Finset.univ)
          (f := fun h ↦ indicator (¬ Used R h s))
          (Finset.mem_univ a)
        change (∑ h ∈ Finset.univ.erase a, indicator (¬ Used R h s)) +
            indicator (¬ Used R a s) =
            ∑ h, indicator (¬ Used R h s) at herase
        rw [ha0, add_zero, unused_column_sum R s] at herase
        rw [show (∑ h ∈ Finset.univ.erase a,
              indicator (Used R a s ∧ ¬ Used R h s)) =
              ∑ h ∈ Finset.univ.erase a, indicator (¬ Used R h s) by
            apply Finset.sum_congr rfl
            intro h _
            simp [indicator, hs],
          herase]
        simp [indicator, hs]
      · simp [indicator, hs]
    _ = k * (n - k) := by
      rw [← Finset.sum_mul, used_symbol_sum R a]

/-! ## The path-component switch -/

/-- The undirected graph underlying the directed two-column graph.  Its edges
are the unordered pairs of symbols occurring in the same row of columns
`a` and `h`. -/
def twoColumnGraph {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n)
    (hah : a ≠ h) : SimpleGraph (Fin n) where
  Adj x y := ∃ i : Fin k,
    (R.row i a = x ∧ R.row i h = y) ∨
      (R.row i a = y ∧ R.row i h = x)
  symm := by
    rintro x y ⟨i, hxy | hxy⟩
    · exact ⟨i, Or.inr ⟨hxy.1, hxy.2⟩⟩
    · exact ⟨i, Or.inl ⟨hxy.1, hxy.2⟩⟩
  loopless := by
    rintro x ⟨i, hxx | hxx⟩
    · exact hah ((R.row i).injective (hxx.1.trans hxx.2.symm))
    · exact hah ((R.row i).injective (hxx.1.trans hxx.2.symm))

theorem twoColumnGraph_row_adj {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (i : Fin k) :
    (twoColumnGraph R a h hah).Adj (R.row i a) (R.row i h) := by
  exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem twoColumnGraph_row_reachable {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (i : Fin k) :
    (twoColumnGraph R a h hah).Reachable (R.row i a) (R.row i h) :=
  (twoColumnGraph_row_adj R a h hah i).reachable

/-- Whether a row belongs to the component containing `start`. -/
def rowInPathComponent {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k) : Prop :=
  (twoColumnGraph R a h hah).Reachable start (R.row i a)

theorem rowInPathComponent_iff_h {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k) :
    rowInPathComponent R a h hah start i ↔
      (twoColumnGraph R a h hah).Reachable start (R.row i h) := by
  constructor
  · intro hi
    exact hi.trans (twoColumnGraph_row_reachable R a h hah i)
  · intro hi
    exact hi.trans (twoColumnGraph_row_reachable R a h hah i).symm

/-- Swap columns `a` and `h` in precisely the rows of the component
containing `start`. -/
noncomputable def switchedRow {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k) : Row n :=
  by
    classical
    exact if rowInPathComponent R a h hah start i then
      (Equiv.swap a h).trans (R.row i)
    else R.row i

theorem switchedRow_apply_of_mem {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k)
    (hi : rowInPathComponent R a h hah start i) (c : Fin n) :
    switchedRow R a h hah start i c = R.row i (Equiv.swap a h c) := by
  simp [switchedRow, hi]

theorem switchedRow_apply_of_not_mem {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k)
    (hi : ¬ rowInPathComponent R a h hah start i) (c : Fin n) :
    switchedRow R a h hah start i c = R.row i c := by
  simp [switchedRow, hi]

theorem switchedRow_apply_a_of_mem {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k)
    (hi : rowInPathComponent R a h hah start i) :
    switchedRow R a h hah start i a = R.row i h := by
  simp [switchedRow_apply_of_mem R a h hah start i hi]

theorem switchedRow_apply_h_of_mem {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k)
    (hi : rowInPathComponent R a h hah start i) :
    switchedRow R a h hah start i h = R.row i a := by
  simp [switchedRow_apply_of_mem R a h hah start i hi]

theorem rowInPathComponent_of_h_eq_a {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i j : Fin k)
    (hi : rowInPathComponent R a h hah start i)
    (hij : R.row i h = R.row j a) :
    rowInPathComponent R a h hah start j := by
  exact hi.trans (by
    simpa [hij] using twoColumnGraph_row_reachable R a h hah i)

theorem rowInPathComponent_of_a_eq_h {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i j : Fin k)
    (hj : rowInPathComponent R a h hah start j)
    (hij : R.row i a = R.row j h) :
    rowInPathComponent R a h hah start i := by
  exact hj.trans (by
    simpa [hij] using twoColumnGraph_row_reachable R a h hah j)

/-- Every column of the switched array is still injective down the rows. -/
theorem switchedRow_column_injective {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (c : Fin n) :
    Function.Injective (fun i ↦ switchedRow R a h hah start i c) := by
  classical
  intro i j hij
  change switchedRow R a h hah start i c =
    switchedRow R a h hah start j c at hij
  by_cases hc_a : c = a
  · subst c
    by_cases hi : rowInPathComponent R a h hah start i
    · by_cases hj : rowInPathComponent R a h hah start j
      · apply rowAtColumn_injective R h
        simpa only [switchedRow_apply_a_of_mem R a h hah start i hi,
          switchedRow_apply_a_of_mem R a h hah start j hj] using hij
      · exfalso
        apply hj
        apply rowInPathComponent_of_h_eq_a R a h hah start i j hi
        calc
          R.row i h = switchedRow R a h hah start i a :=
            (switchedRow_apply_a_of_mem R a h hah start i hi).symm
          _ = switchedRow R a h hah start j a := hij
          _ = R.row j a :=
            switchedRow_apply_of_not_mem R a h hah start j hj a
    · by_cases hj : rowInPathComponent R a h hah start j
      · exfalso
        apply hi
        apply rowInPathComponent_of_a_eq_h R a h hah start i j hj
        calc
          R.row i a = switchedRow R a h hah start i a :=
            (switchedRow_apply_of_not_mem R a h hah start i hi a).symm
          _ = switchedRow R a h hah start j a := hij
          _ = R.row j h :=
            switchedRow_apply_a_of_mem R a h hah start j hj
      · apply rowAtColumn_injective R a
        simpa only [switchedRow_apply_of_not_mem R a h hah start i hi a,
          switchedRow_apply_of_not_mem R a h hah start j hj a] using hij
  · by_cases hc_h : c = h
    · subst c
      by_cases hi : rowInPathComponent R a h hah start i
      · by_cases hj : rowInPathComponent R a h hah start j
        · apply rowAtColumn_injective R a
          simpa only [switchedRow_apply_h_of_mem R a h hah start i hi,
            switchedRow_apply_h_of_mem R a h hah start j hj] using hij
        · exfalso
          apply hj
          apply (rowInPathComponent_iff_h R a h hah start j).2
          rw [← switchedRow_apply_of_not_mem R a h hah start j hj h,
            ← hij, switchedRow_apply_h_of_mem R a h hah start i hi]
          exact hi
      · by_cases hj : rowInPathComponent R a h hah start j
        · exfalso
          apply hi
          apply (rowInPathComponent_iff_h R a h hah start i).2
          rw [← switchedRow_apply_of_not_mem R a h hah start i hi h,
            hij, switchedRow_apply_h_of_mem R a h hah start j hj]
          exact hj
        · apply rowAtColumn_injective R h
          simpa only [switchedRow_apply_of_not_mem R a h hah start i hi h,
            switchedRow_apply_of_not_mem R a h hah start j hj h] using hij
    · have hi_eq : switchedRow R a h hah start i c = R.row i c := by
        by_cases hi : rowInPathComponent R a h hah start i
        · rw [switchedRow_apply_of_mem R a h hah start i hi c,
              Equiv.swap_apply_of_ne_of_ne hc_a hc_h]
        · exact switchedRow_apply_of_not_mem R a h hah start i hi c
      have hj_eq : switchedRow R a h hah start j c = R.row j c := by
        by_cases hj : rowInPathComponent R a h hah start j
        · rw [switchedRow_apply_of_mem R a h hah start j hj c,
              Equiv.swap_apply_of_ne_of_ne hc_a hc_h]
        · exact switchedRow_apply_of_not_mem R a h hah start j hj c
      apply rowAtColumn_injective R c
      exact hi_eq.symm.trans (hij.trans hj_eq)

/-- The Latin rectangle obtained by switching a whole two-column path
component. -/
noncomputable def pathSwitch {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) : LatinRectangle k n where
  row := switchedRow R a h hah start
  compatible := by
    intro i j hij c
    exact fun heq ↦ hij (switchedRow_column_injective R a h hah start c heq)

@[simp] theorem pathSwitch_row {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k) :
    (pathSwitch R a h hah start).row i = switchedRow R a h hah start i := rfl

/-- A component switch only reverses some edges, so the underlying undirected
two-column graph is unchanged. -/
theorem twoColumnGraph_pathSwitch {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) :
    twoColumnGraph (pathSwitch R a h hah start) a h hah =
      twoColumnGraph R a h hah := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  change (∃ i : Fin k,
      ((pathSwitch R a h hah start).row i a = x ∧
          (pathSwitch R a h hah start).row i h = y) ∨
        ((pathSwitch R a h hah start).row i a = y ∧
          (pathSwitch R a h hah start).row i h = x)) ↔
    ∃ i : Fin k,
      (R.row i a = x ∧ R.row i h = y) ∨
        (R.row i a = y ∧ R.row i h = x)
  constructor
  · rintro ⟨i, hi⟩
    by_cases hcomp : rowInPathComponent R a h hah start i
    · rw [pathSwitch_row,
          switchedRow_apply_a_of_mem R a h hah start i hcomp,
          switchedRow_apply_h_of_mem R a h hah start i hcomp] at hi
      exact ⟨i, hi.elim (fun hxy ↦ Or.inr ⟨hxy.2, hxy.1⟩)
        (fun hxy ↦ Or.inl ⟨hxy.2, hxy.1⟩)⟩
    · rw [pathSwitch_row,
          switchedRow_apply_of_not_mem R a h hah start i hcomp a,
          switchedRow_apply_of_not_mem R a h hah start i hcomp h] at hi
      exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    by_cases hcomp : rowInPathComponent R a h hah start i
    · refine ⟨i, ?_⟩
      rw [pathSwitch_row,
          switchedRow_apply_a_of_mem R a h hah start i hcomp,
          switchedRow_apply_h_of_mem R a h hah start i hcomp]
      exact hi.elim (fun hxy ↦ Or.inr ⟨hxy.2, hxy.1⟩)
        (fun hxy ↦ Or.inl ⟨hxy.2, hxy.1⟩)
    · refine ⟨i, ?_⟩
      rw [pathSwitch_row,
          switchedRow_apply_of_not_mem R a h hah start i hcomp a,
          switchedRow_apply_of_not_mem R a h hah start i hcomp h]
      exact hi

theorem rowInPathComponent_after_switch_iff {k n : ℕ}
    (R : LatinRectangle k n) (a h : Fin n) (hah : a ≠ h)
    (start finish : Fin n)
    (hfinish : (twoColumnGraph R a h hah).Reachable start finish)
    (i : Fin k) :
    rowInPathComponent (pathSwitch R a h hah start) a h hah finish i ↔
      rowInPathComponent R a h hah start i := by
  rw [rowInPathComponent, twoColumnGraph_pathSwitch]
  have hedge := twoColumnGraph_row_reachable R a h hah i
  by_cases hi : rowInPathComponent R a h hah start i
  · have hnewa : (pathSwitch R a h hah start).row i a = R.row i h := by
      exact switchedRow_apply_a_of_mem R a h hah start i hi
    rw [hnewa]
    constructor
    · intro _
      exact hi
    · intro _
      exact hfinish.symm.trans (hi.trans hedge)
  · have hnewa : (pathSwitch R a h hah start).row i a = R.row i a := by
      exact switchedRow_apply_of_not_mem R a h hah start i hi a
    rw [hnewa]
    constructor
    · intro hreach
      exfalso
      apply hi
      exact hfinish.trans hreach
    · exact fun hmem ↦ (hi hmem).elim

/-- Switching the same component back from any vertex in that component
recovers the original rectangle. -/
theorem pathSwitch_involution {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start finish : Fin n)
    (hfinish : (twoColumnGraph R a h hah).Reachable start finish) :
    pathSwitch (pathSwitch R a h hah start) a h hah finish = R := by
  apply LatinRectangle.ext
  funext i
  apply Equiv.ext
  intro c
  by_cases hi : rowInPathComponent R a h hah start i
  · have hi' : rowInPathComponent (pathSwitch R a h hah start)
        a h hah finish i :=
      (rowInPathComponent_after_switch_iff R a h hah start finish hfinish i).2 hi
    rw [pathSwitch_row,
        switchedRow_apply_of_mem (pathSwitch R a h hah start)
          a h hah finish i hi' c,
        pathSwitch_row,
        switchedRow_apply_of_mem R a h hah start i hi]
    simp
  · have hi' : ¬ rowInPathComponent (pathSwitch R a h hah start)
        a h hah finish i := fun hmem ↦
      hi ((rowInPathComponent_after_switch_iff R a h hah start finish hfinish i).1 hmem)
    rw [pathSwitch_row,
        switchedRow_apply_of_not_mem (pathSwitch R a h hah start)
          a h hah finish i hi' c,
        pathSwitch_row,
        switchedRow_apply_of_not_mem R a h hah start i hi c]

/-! ## Endpoints of a path component -/

/-- Once a simple walk leaves a vertex along the row edge in its forward
orientation, it continues in the forward orientation and therefore ends at
a symbol used in the second column.  This is the finite, directed-path core
of the switching argument. -/
theorem forward_path_ends_used_second {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (i : Fin k) (u z : Fin n)
    (hiu : R.row i h = u)
    (q : (twoColumnGraph R a h hah).Walk u z)
    (hq : (SimpleGraph.Walk.cons
      (show (twoColumnGraph R a h hah).Adj (R.row i a) u by
        simpa [← hiu] using twoColumnGraph_row_adj R a h hah i) q).IsPath) :
    Used R h z := by
  induction q generalizing i with
  | nil =>
      exact ⟨i, hiu⟩
  | @cons u v z hadj q ih =>
      have hqtail : (SimpleGraph.Walk.cons hadj q).IsPath := hq.of_cons
      have hadj0 := hadj
      rcases hadj with ⟨j, horient | horient⟩
      · apply ih j horient.2
        apply SimpleGraph.Walk.IsPath.mk'
        simpa only [SimpleGraph.Walk.support_cons, horient.1] using
          hqtail.support_nodup
      · have hvh : R.row j h = R.row i h := horient.2.trans hiu.symm
        have hji : j = i := rowAtColumn_injective R h hvh
        subst j
        have hnot : R.row i a ∉
            (SimpleGraph.Walk.cons hadj0 q).support :=
          (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq |>.2
        exfalso
        apply hnot
        simp [horient.1]

/-- A component contains at most one symbol absent from the second column.
In particular, path starts are unique within their component. -/
theorem pathStart_unique_in_component {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (x z : Fin n)
    (hx : ¬ Used R h x) (hz : ¬ Used R h z)
    (hreach : (twoColumnGraph R a h hah).Reachable x z) : x = z := by
  apply hreach.elim_path
  intro p
  rcases p with ⟨p, hp⟩
  cases p with
  | nil => rfl
  | @cons _ v _ hadj q =>
      rcases hadj with ⟨i, horient | horient⟩
      · have hxa : R.row i a = x := horient.1
        have hvh : R.row i h = v := horient.2
        subst x
        subst v
        exact (hz (forward_path_ends_used_second R a h hah i
          (R.row i h) z rfl q hp)).elim
      · exact (hx ⟨i, horient.2⟩).elim

/-- Interchanging the two columns does not change the underlying undirected
two-column graph. -/
theorem twoColumnGraph_swap {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) :
    twoColumnGraph R h a hah.symm = twoColumnGraph R a h hah := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  change (∃ i : Fin k,
      (R.row i h = x ∧ R.row i a = y) ∨
        (R.row i h = y ∧ R.row i a = x)) ↔
    ∃ i : Fin k,
      (R.row i a = x ∧ R.row i h = y) ∨
        (R.row i a = y ∧ R.row i h = x)
  constructor <;> rintro ⟨i, hi⟩
  · exact ⟨i, hi.elim (fun hxy ↦ Or.inr ⟨hxy.2, hxy.1⟩)
      (fun hxy ↦ Or.inl ⟨hxy.2, hxy.1⟩)⟩
  · exact ⟨i, hi.elim (fun hxy ↦ Or.inr ⟨hxy.2, hxy.1⟩)
      (fun hxy ↦ Or.inl ⟨hxy.2, hxy.1⟩)⟩

/-- Rows in the component selected by a path start. -/
noncomputable def componentRows {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (rowInPathComponent R a h hah start)

/-- First-column symbols appearing on the selected component. -/
noncomputable def componentFirstSymbols {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) : Finset (Fin n) := by
  classical
  exact (componentRows R a h hah start).image (fun i ↦ R.row i a)

/-- Second-column symbols appearing on the selected component. -/
noncomputable def componentSecondSymbols {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) : Finset (Fin n) := by
  classical
  exact (componentRows R a h hah start).image (fun i ↦ R.row i h)

theorem component_symbol_cards_eq {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) :
    (componentFirstSymbols R a h hah start).card =
      (componentSecondSymbols R a h hah start).card := by
  classical
  calc
    (componentFirstSymbols R a h hah start).card =
        (componentRows R a h hah start).card := by
      exact Finset.card_image_of_injective _ (rowAtColumn_injective R a)
    _ = (componentSecondSymbols R a h hah start).card := by
      exact (Finset.card_image_of_injective _
        (rowAtColumn_injective R h)).symm

/-- Every path start has an oppositely oriented endpoint in the same
component. -/
theorem pathEndpoint_exists {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    ∃ finish : Fin n, Used R h finish ∧ ¬ Used R a finish ∧
      (twoColumnGraph R a h hah).Reachable start finish := by
  classical
  let A := componentFirstSymbols R a h hah start
  let B := componentSecondSymbols R a h hah start
  have hxA : start ∈ A := by
    rcases hstart.1 with ⟨i, hi⟩
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, hi⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    change (twoColumnGraph R a h hah).Reachable start (R.row i a)
    simp [hi]
  have hxB : start ∉ B := by
    intro hx
    rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
    exact hstart.2 ⟨i, hi⟩
  have hcard : A.card = B.card :=
    component_symbol_cards_eq R a h hah start
  have hex : ∃ finish, finish ∈ B ∧ finish ∉ A := by
    by_contra hnone
    have hBA : B ⊆ A := by
      intro y hyB
      by_contra hyA
      exact hnone ⟨y, hyB, hyA⟩
    have hBAeq : B = A :=
      Finset.eq_of_subset_of_card_le hBA hcard.le
    apply hxB
    rw [hBAeq]
    exact hxA
  rcases hex with ⟨finish, hyB, hyA⟩
  rcases Finset.mem_image.mp hyB with ⟨i, hirows, hih⟩
  have hicomp : rowInPathComponent R a h hah start i :=
    (Finset.mem_filter.mp hirows).2
  have hreach : (twoColumnGraph R a h hah).Reachable start finish := by
    have hi := (rowInPathComponent_iff_h R a h hah start i).1 hicomp
    simpa [hih] using hi
  refine ⟨finish, ⟨i, hih⟩, ?_, hreach⟩
  rintro ⟨j, hja⟩
  apply hyA
  apply Finset.mem_image.mpr
  refine ⟨j, ?_, hja⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ j, ?_⟩
  change (twoColumnGraph R a h hah).Reachable start (R.row j a)
  simpa [hja] using hreach

/-- The oppositely oriented endpoint of a path component is unique. -/
theorem pathEndpoint_unique {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start y z : Fin n)
    (hy : ¬ Used R a y) (hz : ¬ Used R a z)
    (hry : (twoColumnGraph R a h hah).Reachable start y)
    (hrz : (twoColumnGraph R a h hah).Reachable start z) : y = z := by
  apply pathStart_unique_in_component R h a hah.symm y z hy hz
  rw [twoColumnGraph_swap]
  exact hry.symm.trans hrz

/-- The canonical terminal symbol of the path beginning at `start`. -/
noncomputable def pathEndpoint {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) : Fin n :=
  Classical.choose (pathEndpoint_exists R a h hah start hstart)

theorem pathEndpoint_used_second {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    Used R h (pathEndpoint R a h hah start hstart) :=
  (Classical.choose_spec (pathEndpoint_exists R a h hah start hstart)).1

theorem pathEndpoint_unused_first {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    ¬ Used R a (pathEndpoint R a h hah start hstart) :=
  (Classical.choose_spec (pathEndpoint_exists R a h hah start hstart)).2.1

theorem pathEndpoint_reachable {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    (twoColumnGraph R a h hah).Reachable start
      (pathEndpoint R a h hah start hstart) :=
  (Classical.choose_spec (pathEndpoint_exists R a h hah start hstart)).2.2

/-- Membership change in the anchor column under a path switch. -/
theorem used_pathSwitch_first_iff {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start finish s : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start)
    (hfinish : Used R h finish ∧ ¬ Used R a finish)
    (hreach : (twoColumnGraph R a h hah).Reachable start finish) :
    Used (pathSwitch R a h hah start) a s ↔
      (Used R a s ∧ s ≠ start) ∨ s = finish := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hicomp : rowInPathComponent R a h hah start i
    · have his : R.row i h = s := by
        simpa only [pathSwitch_row,
          switchedRow_apply_a_of_mem R a h hah start i hicomp] using hi
      by_cases hsa : Used R a s
      · left
        refine ⟨hsa, ?_⟩
        intro hse
        apply hstart.2
        exact ⟨i, his.trans hse⟩
      · right
        apply pathEndpoint_unique R a h hah start s finish hsa hfinish.2
        · have hr := (rowInPathComponent_iff_h R a h hah start i).1 hicomp
          simpa [his] using hr
        · exact hreach
    · have his : R.row i a = s := by
        simpa only [pathSwitch_row,
          switchedRow_apply_of_not_mem R a h hah start i hicomp a] using hi
      left
      refine ⟨⟨i, his⟩, ?_⟩
      intro hse
      apply hicomp
      change (twoColumnGraph R a h hah).Reachable start (R.row i a)
      simp [his, hse]
  · rintro (hs | rfl)
    · rcases hs with ⟨⟨i, his⟩, hsne⟩
      by_cases hicomp : rowInPathComponent R a h hah start i
      · have hrs : (twoColumnGraph R a h hah).Reachable start s := by
          simpa [rowInPathComponent, his] using hicomp
        have hsh : Used R h s := by
          by_contra hnot
          have heq := pathStart_unique_in_component R a h hah start s
            hstart.2 hnot hrs
          exact hsne heq.symm
        rcases hsh with ⟨j, hjs⟩
        have hjcomp : rowInPathComponent R a h hah start j :=
          (rowInPathComponent_iff_h R a h hah start j).2 (by
            simpa [hjs] using hrs)
        exact ⟨j, by
          simpa only [pathSwitch_row,
            switchedRow_apply_a_of_mem R a h hah start j hjcomp] using hjs⟩
      · exact ⟨i, by
          simpa only [pathSwitch_row,
            switchedRow_apply_of_not_mem R a h hah start i hicomp a] using his⟩
    · rcases hfinish.1 with ⟨i, hi⟩
      have hicomp : rowInPathComponent R a h hah start i :=
        (rowInPathComponent_iff_h R a h hah start i).2 (by
          simpa [hi] using hreach)
      exact ⟨i, by
        simpa only [pathSwitch_row,
          switchedRow_apply_a_of_mem R a h hah start i hicomp] using hi⟩

/-- Reversing the column order and choosing the opposite endpoint describes
the same switched rectangle. -/
theorem pathSwitch_swap_eq {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start finish : Fin n)
    (hreach : (twoColumnGraph R a h hah).Reachable start finish) :
    pathSwitch R h a hah.symm finish = pathSwitch R a h hah start := by
  apply LatinRectangle.ext
  funext i
  apply Equiv.ext
  intro c
  have hcomp : rowInPathComponent R h a hah.symm finish i ↔
      rowInPathComponent R a h hah start i := by
    rw [rowInPathComponent, twoColumnGraph_swap]
    constructor
    · intro hi
      exact hreach.trans (hi.trans
        (twoColumnGraph_row_reachable R a h hah i).symm)
    · intro hi
      exact hreach.symm.trans
        (hi.trans (twoColumnGraph_row_reachable R a h hah i))
  by_cases hi : rowInPathComponent R a h hah start i
  · have hi' := hcomp.2 hi
    rw [pathSwitch_row,
      switchedRow_apply_of_mem R h a hah.symm finish i hi' c,
      pathSwitch_row,
      switchedRow_apply_of_mem R a h hah start i hi c,
      Equiv.swap_comm]
  · have hi' : ¬ rowInPathComponent R h a hah.symm finish i :=
      fun hmem ↦ hi (hcomp.1 hmem)
    rw [pathSwitch_row,
      switchedRow_apply_of_not_mem R h a hah.symm finish i hi' c,
      pathSwitch_row,
      switchedRow_apply_of_not_mem R a h hah start i hi c]

/-- Membership change in the partner column under a path switch. -/
theorem used_pathSwitch_second_iff {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start finish s : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start)
    (hfinish : Used R h finish ∧ ¬ Used R a finish)
    (hreach : (twoColumnGraph R a h hah).Reachable start finish) :
    Used (pathSwitch R a h hah start) h s ↔
      (Used R h s ∧ s ≠ finish) ∨ s = start := by
  rw [← pathSwitch_swap_eq R a h hah start finish hreach]
  apply used_pathSwitch_first_iff R h a hah.symm finish start s
  · exact hfinish
  · exact hstart
  · rw [twoColumnGraph_swap]
    exact hreach.symm

theorem pathEndpoint_ne_start {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    pathEndpoint R a h hah start hstart ≠ start := by
  intro heq
  apply pathEndpoint_unused_first R a h hah start hstart
  rw [heq]
  exact hstart.1

/-- After switching, the old endpoint is a path start in the new rectangle. -/
theorem pathEndpoint_isStart_after_switch {k n : ℕ}
    (R : LatinRectangle k n) (a h : Fin n) (hah : a ≠ h)
    (start : Fin n) (hstart : Used R a start ∧ ¬ Used R h start) :
    let finish := pathEndpoint R a h hah start hstart
    Used (pathSwitch R a h hah start) a finish ∧
      ¬ Used (pathSwitch R a h hah start) h finish := by
  let finish := pathEndpoint R a h hah start hstart
  have hfinish : Used R h finish ∧ ¬ Used R a finish :=
    ⟨pathEndpoint_used_second R a h hah start hstart,
      pathEndpoint_unused_first R a h hah start hstart⟩
  have hreach := pathEndpoint_reachable R a h hah start hstart
  have hne := pathEndpoint_ne_start R a h hah start hstart
  constructor
  · rw [used_pathSwitch_first_iff R a h hah start finish finish
      hstart hfinish hreach]
    exact Or.inr rfl
  · rw [used_pathSwitch_second_iff R a h hah start finish finish
      hstart hfinish hreach]
    rintro (hbad | heq)
    · exact hbad.2 rfl
    · exact hne heq

/-- The endpoint selected after reversing a switched path is the original
start. -/
theorem pathEndpoint_after_switch {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    let finish := pathEndpoint R a h hah start hstart
    let R' := pathSwitch R a h hah start
    pathEndpoint R' a h hah finish
      (pathEndpoint_isStart_after_switch R a h hah start hstart) = start := by
  let finish := pathEndpoint R a h hah start hstart
  let R' := pathSwitch R a h hah start
  let hfinishStart := pathEndpoint_isStart_after_switch R a h hah start hstart
  have hfinish : Used R h finish ∧ ¬ Used R a finish :=
    ⟨pathEndpoint_used_second R a h hah start hstart,
      pathEndpoint_unused_first R a h hah start hstart⟩
  have hreach := pathEndpoint_reachable R a h hah start hstart
  have hne := pathEndpoint_ne_start R a h hah start hstart
  apply pathEndpoint_unique R' a h hah finish
    (pathEndpoint R' a h hah finish hfinishStart) start
  · exact pathEndpoint_unused_first R' a h hah finish hfinishStart
  · change ¬ Used (pathSwitch R a h hah start) a start
    rw [used_pathSwitch_first_iff R a h hah start finish start
      hstart hfinish hreach]
    rintro (hbad | heq)
    · exact hbad.2 rfl
    · exact hne heq.symm
  · exact pathEndpoint_reachable R' a h hah finish hfinishStart
  · change (twoColumnGraph (pathSwitch R a h hah start) a h hah).Reachable
      finish start
    rw [twoColumnGraph_pathSwitch]
    exact hreach.symm

/-! ## Decorated-state involution -/

/-- A rectangle together with an anchored partner column and the unique start
symbol of one of its path components. -/
def DecoratedState (k n : ℕ) (a : Fin n) :=
  {x : LatinRectangle k n × (Fin n × Fin n) //
    x.2.1 ≠ a ∧ Used x.1 a x.2.2 ∧ ¬ Used x.1 x.2.1 x.2.2}

instance (k n : ℕ) (a : Fin n) : Finite (DecoratedState k n a) := by
  unfold DecoratedState
  infer_instance

noncomputable instance (k n : ℕ) (a : Fin n) :
    Fintype (DecoratedState k n a) := Fintype.ofFinite _

/-- Switch the path decorating a state, retaining the same partner and using
the old terminal symbol as the reversed path's start. -/
noncomputable def decoratedSwitch {k n : ℕ} (a : Fin n)
    (X : DecoratedState k n a) : DecoratedState k n a := by
  let R := X.1.1
  let h := X.1.2.1
  let start := X.1.2.2
  have hah : a ≠ h := X.2.1.symm
  have hstart : Used R a start ∧ ¬ Used R h start := X.2.2
  let finish := pathEndpoint R a h hah start hstart
  let R' := pathSwitch R a h hah start
  exact ⟨(R', (h, finish)), X.2.1,
    pathEndpoint_isStart_after_switch R a h hah start hstart⟩

/-- The decorated path switch is literally an involution. -/
theorem decoratedSwitch_involutive {k n : ℕ} (a : Fin n) :
    Function.Involutive (decoratedSwitch (k := k) (n := n) a) := by
  rintro ⟨⟨R, h, start⟩, hvalid⟩
  rcases hvalid with ⟨hha, hstart⟩
  let hah : a ≠ h := hha.symm
  let finish := pathEndpoint R a h hah start hstart
  let R' := pathSwitch R a h hah start
  have hfinishStart := pathEndpoint_isStart_after_switch R a h hah start hstart
  apply Subtype.ext
  change (pathSwitch R' a h hah finish,
      (h, pathEndpoint R' a h hah finish hfinishStart)) =
    (R, (h, start))
  apply Prod.ext
  · exact pathSwitch_involution R a h hah start finish
      (pathEndpoint_reachable R a h hah start hstart)
  · apply Prod.ext
    · rfl
    · exact pathEndpoint_after_switch R a h hah start hstart

/-- Decorations lying over one fixed rectangle. -/
def AnchoredDecoration {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :=
  {p : Fin n × Fin n //
    p.1 ≠ a ∧ Used R a p.2 ∧ ¬ Used R p.1 p.2}

instance {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :
    Finite (AnchoredDecoration R a) := by
  unfold AnchoredDecoration
  infer_instance

noncomputable instance {k n : ℕ} (R : LatinRectangle k n) (a : Fin n) :
    Fintype (AnchoredDecoration R a) := Fintype.ofFinite _

theorem natCard_subtype_eq_sum_indicator {α : Type*} [Fintype α]
    (P : α → Prop) :
    Nat.card {x // P x} = ∑ x, indicator (P x) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [indicator, hx]

/-- Every rectangle has exactly `k(n-k)` anchored decorations. -/
theorem anchoredDecoration_card_eq {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) :
    Fintype.card (AnchoredDecoration R a) = k * (n - k) := by
  classical
  calc
    Fintype.card (AnchoredDecoration R a) =
        ∑ p : Fin n × Fin n,
          indicator (p.1 ≠ a ∧ Used R a p.2 ∧ ¬ Used R p.1 p.2) := by
      calc
        Fintype.card (AnchoredDecoration R a) =
            Nat.card (AnchoredDecoration R a) :=
          (Nat.card_eq_fintype_card).symm
        _ = _ := natCard_subtype_eq_sum_indicator _
    _ = ∑ h : Fin n, ∑ s : Fin n,
          indicator (h ≠ a ∧ Used R a s ∧ ¬ Used R h s) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ h ∈ Finset.univ.erase a,
          ∑ s : Fin n, indicator (Used R a s ∧ ¬ Used R h s) := by
      let F : Fin n → ℕ := fun h ↦ ∑ s : Fin n,
        indicator (h ≠ a ∧ Used R a s ∧ ¬ Used R h s)
      have ha0 : F a = 0 := by simp [F, indicator]
      have herase := Finset.sum_erase_add
        (s := Finset.univ) (f := F) (Finset.mem_univ a)
      rw [ha0, add_zero] at herase
      rw [← herase]
      apply Finset.sum_congr rfl
      intro h hh
      have hne : h ≠ a := Finset.ne_of_mem_erase hh
      apply Finset.sum_congr rfl
      intro s _
      simp [indicator, hne]
    _ = anchoredPathCount R a := by
      simp only [anchoredPathCount, pathStartCount]
    _ = k * (n - k) := anchoredPathCount_eq R a

/-- The involution as a permutation of the finite decorated state space. -/
noncomputable def decoratedSwitchEquiv {k n : ℕ} (a : Fin n) :
    DecoratedState k n a ≃ DecoratedState k n a where
  toFun := decoratedSwitch a
  invFun := decoratedSwitch a
  left_inv := decoratedSwitch_involutive a
  right_inv := decoratedSwitch_involutive a

/-- Finite-sum form of exchangeability of the switched rectangle pair. -/
theorem decoratedSwitch_pair_sum_comm {k n : ℕ} (a : Fin n)
    {A : Type*} [AddCommMonoid A]
    (f : LatinRectangle k n → LatinRectangle k n → A) :
    (∑ X : DecoratedState k n a,
      f X.1.1 (decoratedSwitch a X).1.1) =
    ∑ X : DecoratedState k n a,
      f (decoratedSwitch a X).1.1 X.1.1 := by
  apply Fintype.sum_equiv (decoratedSwitchEquiv a)
  intro X
  have hinv := decoratedSwitch_involutive a X
  change f X.1.1 (decoratedSwitch a X).1.1 =
    f (decoratedSwitch a (decoratedSwitch a X)).1.1
      (decoratedSwitch a X).1.1
  rw [hinv]

/-! ## Reindexing starts by endpoints -/

def PathStartAt {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :=
  {s : Fin n // Used R a s ∧ ¬ Used R h s}

def PathEndAt {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :=
  {s : Fin n // Used R h s ∧ ¬ Used R a s}

instance {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :
    Finite (PathStartAt R a h) := by
  unfold PathStartAt
  infer_instance

instance {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :
    Finite (PathEndAt R a h) := by
  unfold PathEndAt
  infer_instance

noncomputable instance {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :
    Fintype (PathStartAt R a h) := Fintype.ofFinite _

noncomputable instance {k n : ℕ} (R : LatinRectangle k n) (a h : Fin n) :
    Fintype (PathEndAt R a h) := Fintype.ofFinite _

/-- Reversing the column order sends the canonical terminal back to the
canonical start, without first performing a switch. -/
theorem pathEndpoint_reverse_columns {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n)
    (hstart : Used R a start ∧ ¬ Used R h start) :
    let finish := pathEndpoint R a h hah start hstart
    let hfinish : Used R h finish ∧ ¬ Used R a finish :=
      ⟨pathEndpoint_used_second R a h hah start hstart,
        pathEndpoint_unused_first R a h hah start hstart⟩
    pathEndpoint R h a hah.symm finish hfinish = start := by
  let finish := pathEndpoint R a h hah start hstart
  let hfinish : Used R h finish ∧ ¬ Used R a finish :=
    ⟨pathEndpoint_used_second R a h hah start hstart,
      pathEndpoint_unused_first R a h hah start hstart⟩
  apply pathEndpoint_unique R h a hah.symm finish
    (pathEndpoint R h a hah.symm finish hfinish) start
  · exact pathEndpoint_unused_first R h a hah.symm finish hfinish
  · exact hstart.2
  · exact pathEndpoint_reachable R h a hah.symm finish hfinish
  · rw [twoColumnGraph_swap]
    exact (pathEndpoint_reachable R a h hah start hstart).symm

/-- A path start and its terminal symbol give a bijection between the two
opposite set differences. -/
noncomputable def pathEndpointEquiv {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) :
    PathStartAt R a h ≃ PathEndAt R a h where
  toFun x :=
    ⟨pathEndpoint R a h hah x.1 x.2,
      pathEndpoint_used_second R a h hah x.1 x.2,
      pathEndpoint_unused_first R a h hah x.1 x.2⟩
  invFun y :=
    ⟨pathEndpoint R h a hah.symm y.1 y.2,
      pathEndpoint_used_second R h a hah.symm y.1 y.2,
      pathEndpoint_unused_first R h a hah.symm y.1 y.2⟩
  left_inv x := by
    apply Subtype.ext
    exact pathEndpoint_reverse_columns R a h hah x.1 x.2
  right_inv y := by
    apply Subtype.ext
    exact pathEndpoint_reverse_columns R h a hah.symm y.1 y.2

end LatinRectangles
