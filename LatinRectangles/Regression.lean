import LatinRectangles.Switching

/-!
# Codegree regression from the anchored switch

This file turns the path involution into the exact endpoint-incidence counts
and codegree regression identities of Section 6.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The natural-number codegree, before coercion to `ℝ`. -/
noncomputable def codegreeNat {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) : ℕ :=
  ∑ s, indicator (Used R a s ∧ Used R b s)

theorem indicator_and (P Q : Prop) :
    indicator (P ∧ Q) = indicator P * indicator Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [indicator, hP, hQ]

/-- Summation over a subtype can be written with an indicator on the ambient
finite type. -/
theorem sum_indicator_subtype {α : Type*} [Fintype α]
    (P Q : α → Prop) [Fintype {x // P x}] :
    (∑ x : {x // P x}, indicator (Q x.1)) =
      ∑ x : α, indicator (P x ∧ Q x) := by
  classical
  rw [← natCard_subtype_eq_sum_indicator (α := {x // P x})
    (fun x ↦ Q x.1)]
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)]
  exact natCard_subtype_eq_sum_indicator (fun x ↦ P x ∧ Q x)

theorem sum_indicator_pathStart {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (Q : Fin n → Prop) :
    (∑ x : PathStartAt R a h, indicator (Q x.1)) =
      ∑ s : Fin n,
        indicator ((Used R a s ∧ ¬ Used R h s) ∧ Q s) := by
  classical
  calc
    (∑ x : PathStartAt R a h, indicator (Q x.1)) =
        Nat.card {x : PathStartAt R a h // Q x.1} :=
      (natCard_subtype_eq_sum_indicator (α := PathStartAt R a h)
        (fun x ↦ Q x.1)).symm
    _ = Nat.card {s : Fin n //
          (Used R a s ∧ ¬ Used R h s) ∧ Q s} := by
      exact Nat.card_congr
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun s : Fin n ↦ Used R a s ∧ ¬ Used R h s) Q)
    _ = _ := natCard_subtype_eq_sum_indicator _

theorem sum_indicator_pathEnd {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (Q : Fin n → Prop) :
    (∑ x : PathEndAt R a h, indicator (Q x.1)) =
      ∑ s : Fin n,
        indicator ((Used R h s ∧ ¬ Used R a s) ∧ Q s) := by
  classical
  calc
    (∑ x : PathEndAt R a h, indicator (Q x.1)) =
        Nat.card {x : PathEndAt R a h // Q x.1} :=
      (natCard_subtype_eq_sum_indicator (α := PathEndAt R a h)
        (fun x ↦ Q x.1)).symm
    _ = Nat.card {s : Fin n //
          (Used R h s ∧ ¬ Used R a s) ∧ Q s} := by
      exact Nat.card_congr
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun s : Fin n ↦ Used R h s ∧ ¬ Used R a s) Q)
    _ = _ := natCard_subtype_eq_sum_indicator _

theorem codegreeNat_cast {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) : (codegreeNat R a b : ℝ) = codegree R a b := by
  classical
  rw [codegreeNat, codegree]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [indicator_and]
  simp only [Nat.cast_mul, usedMatrix]

/-- Symbols of `b` outside `a` number `k-Z`. -/
theorem codegreeNat_add_difference {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) :
    codegreeNat R a b +
      (∑ s, indicator (Used R b s ∧ ¬ Used R a s)) = k := by
  classical
  rw [codegreeNat]
  calc
    (∑ s, indicator (Used R a s ∧ Used R b s)) +
        (∑ s, indicator (Used R b s ∧ ¬ Used R a s)) =
        ∑ s, indicator (Used R b s) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : Used R a s <;> by_cases hb : Used R b s <;>
        simp [indicator, ha, hb]
    _ = k := used_symbol_sum R b

/-- Total negative endpoint incidences in the conditional regression count. -/
noncomputable def negativeEndpointIncidence {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℕ :=
  ∑ h ∈ Finset.univ.erase a,
    ∑ x : PathStartAt R a h,
      indicator (Used R b x.1 ∧ h ≠ b)

theorem negativeEndpointIncidence_eq {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) :
    negativeEndpointIncidence R a b =
      codegreeNat R a b * (n - k) := by
  classical
  rw [negativeEndpointIncidence]
  calc
    (∑ h ∈ Finset.univ.erase a,
        ∑ x : PathStartAt R a h,
          indicator (Used R b x.1 ∧ h ≠ b)) =
        ∑ h ∈ Finset.univ.erase a, ∑ s : Fin n,
          indicator ((Used R a s ∧ ¬ Used R h s) ∧
            (Used R b s ∧ h ≠ b)) := by
      apply Finset.sum_congr rfl
      intro h _
      exact sum_indicator_pathStart R a h
        (fun s : Fin n ↦ Used R b s ∧ h ≠ b)
    _ = ∑ s : Fin n, indicator (Used R a s ∧ Used R b s) * (n - k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : Used R a s
      · by_cases hb : Used R b s
        · have ha0 : indicator (¬ Used R a s) = 0 :=
            (indicator_eq_zero_iff _).2 (fun hnot ↦ hnot ha)
          have herase := Finset.sum_erase_add
            (s := Finset.univ)
            (f := fun h ↦ indicator (¬ Used R h s))
            (Finset.mem_univ a)
          change (∑ h ∈ Finset.univ.erase a, indicator (¬ Used R h s)) +
              indicator (¬ Used R a s) =
              ∑ h, indicator (¬ Used R h s) at herase
          rw [ha0, add_zero, unused_column_sum R s] at herase
          rw [show (∑ h ∈ Finset.univ.erase a,
                indicator ((Used R a s ∧ ¬ Used R h s) ∧
                  (Used R b s ∧ h ≠ b))) =
                ∑ h ∈ Finset.univ.erase a,
                  indicator (¬ Used R h s) by
              apply Finset.sum_congr rfl
              intro h _
              by_cases hh : Used R h s <;> by_cases hhb : h = b <;>
                simp [indicator, ha, hb, hh, hhb],
            herase]
          simp [indicator, ha, hb]
        · simp [indicator, hb]
      · simp [indicator, ha]
    _ = codegreeNat R a b * (n - k) := by
      rw [← Finset.sum_mul, codegreeNat]

/-- Total positive endpoint incidences, with the partner `b` omitted because
that switch leaves the codegree unchanged. -/
noncomputable def positiveEndpointIncidence {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℕ :=
  ∑ H : ↥(Finset.univ.erase a),
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    ∑ x : PathStartAt R a h,
      indicator (h ≠ b ∧ Used R b ((pathEndpointEquiv R a h hah) x).1)

theorem positiveEndpointIncidence_eq {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    positiveEndpointIncidence R a b =
      (k - codegreeNat R a b) * (k - 1) := by
  classical
  rw [positiveEndpointIncidence]
  calc
    (∑ H : ↥(Finset.univ.erase a),
        let h := H.1
        let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
        ∑ x : PathStartAt R a h,
          indicator (h ≠ b ∧
            Used R b ((pathEndpointEquiv R a h hah) x).1)) =
        ∑ H : ↥(Finset.univ.erase a),
          ∑ y : PathEndAt R a H.1,
            indicator (H.1 ≠ b ∧ Used R b y.1) := by
      apply Finset.sum_congr rfl
      intro H _
      let hah : a ≠ H.1 := (Finset.ne_of_mem_erase H.2).symm
      exact (pathEndpointEquiv R a H.1 hah).sum_comp
        (fun y : PathEndAt R a H.1 ↦
          indicator (H.1 ≠ b ∧ Used R b y.1))
    _ = ∑ H : ↥(Finset.univ.erase a), ∑ s : Fin n,
          indicator ((Used R H.1 s ∧ ¬ Used R a s) ∧
            (H.1 ≠ b ∧ Used R b s)) := by
      apply Finset.sum_congr rfl
      intro H _
      exact sum_indicator_pathEnd R a H.1
        (fun s : Fin n ↦ H.1 ≠ b ∧ Used R b s)
    _ = ∑ h ∈ Finset.univ.erase a, ∑ s : Fin n,
          indicator ((Used R h s ∧ ¬ Used R a s) ∧
            (h ≠ b ∧ Used R b s)) := by
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach (Finset.univ.erase a)
          (fun h ↦ ∑ s : Fin n,
            indicator ((Used R h s ∧ ¬ Used R a s) ∧
              (h ≠ b ∧ Used R b s))))
    _ = ∑ s : Fin n,
          indicator (Used R b s ∧ ¬ Used R a s) * (k - 1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : Used R a s
      · simp [indicator, ha]
      · by_cases hb : Used R b s
        · let S := Finset.univ.erase a
          let f : Fin n → ℕ := fun h ↦ indicator (Used R h s)
          let g : Fin n → ℕ := fun h ↦ indicator (Used R h s ∧ h ≠ b)
          have ha0 : f a = 0 := (indicator_eq_zero_iff _).2 ha
          have heraseA := Finset.sum_erase_add
            (s := Finset.univ) (f := f) (Finset.mem_univ a)
          change (∑ h ∈ S, f h) + f a = ∑ h, f h at heraseA
          rw [ha0, add_zero, show (∑ h, f h) = k by
            simpa [f] using used_column_sum R s] at heraseA
          have hbmem : b ∈ S := by
            exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          have hb1 : f b = 1 := (indicator_eq_one_iff _).2 hb
          have heraseB := Finset.sum_erase_add (s := S) (f := f) hbmem
          rw [hb1, heraseA] at heraseB
          have hgb0 : g b = 0 := by simp [g, indicator]
          have hgerase := Finset.sum_erase_add (s := S) (f := g) hbmem
          rw [hgb0, add_zero] at hgerase
          have hgf : (∑ h ∈ S.erase b, g h) =
              ∑ h ∈ S.erase b, f h := by
            apply Finset.sum_congr rfl
            intro h hh
            have hne : h ≠ b := Finset.ne_of_mem_erase hh
            by_cases hu : Used R h s <;> simp [f, g, indicator, hu, hne]
          change (∑ h ∈ S,
              indicator ((Used R h s ∧ ¬ Used R a s) ∧
                (h ≠ b ∧ Used R b s))) =
              indicator (Used R b s ∧ ¬ Used R a s) * (k - 1)
          have hleft : (∑ h ∈ S,
              indicator ((Used R h s ∧ ¬ Used R a s) ∧
                (h ≠ b ∧ Used R b s))) = ∑ h ∈ S, g h := by
            apply Finset.sum_congr rfl
            intro h _
            by_cases hu : Used R h s <;>
              simp [g, indicator, ha, hb, hu]
          calc
            (∑ h ∈ S,
                indicator ((Used R h s ∧ ¬ Used R a s) ∧
                  (h ≠ b ∧ Used R b s))) = ∑ h ∈ S, g h := hleft
            _ = ∑ h ∈ S.erase b, g h := hgerase.symm
            _ = ∑ h ∈ S.erase b, f h := hgf
            _ = k - 1 := by omega
            _ = indicator (Used R b s ∧ ¬ Used R a s) * (k - 1) := by
              simp [indicator, ha, hb]
        · simp [indicator, hb]
    _ = (k - codegreeNat R a b) * (k - 1) := by
      rw [← Finset.sum_mul]
      have hd := codegreeNat_add_difference R a b
      have hdiff : (∑ s, indicator (Used R b s ∧ ¬ Used R a s)) =
          k - codegreeNat R a b := by omega
      rw [hdiff]

/-! ## Pointwise codegree change -/

theorem pathSwitch_row_other {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start : Fin n) (i : Fin k)
    (c : Fin n) (hca : c ≠ a) (hch : c ≠ h) :
    (pathSwitch R a h hah start).row i c = R.row i c := by
  classical
  by_cases hi : rowInPathComponent R a h hah start i
  · rw [pathSwitch_row,
      switchedRow_apply_of_mem R a h hah start i hi c,
      Equiv.swap_apply_of_ne_of_ne hca hch]
  · exact switchedRow_apply_of_not_mem R a h hah start i hi c

theorem used_pathSwitch_other_iff {k n : ℕ} (R : LatinRectangle k n)
    (a h : Fin n) (hah : a ≠ h) (start c s : Fin n)
    (hca : c ≠ a) (hch : c ≠ h) :
    Used (pathSwitch R a h hah start) c s ↔ Used R c s := by
  constructor <;> rintro ⟨i, hi⟩
  · exact ⟨i, (pathSwitch_row_other R a h hah start i c hca hch).symm.trans hi⟩
  · exact ⟨i, (pathSwitch_row_other R a h hah start i c hca hch).trans hi⟩

theorem sum_indicator_eq_indicator_at {n : ℕ} (x : Fin n)
    (P : Fin n → Prop) :
    (∑ s, indicator (s = x ∧ P s)) = indicator (P x) := by
  classical
  calc
    (∑ s, indicator (s = x ∧ P s)) =
        ∑ s, indicator (s = x ∧ P x) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s = x
      · subst s
        rfl
      · simp [indicator, hs]
    _ = indicator (P x) := by
      by_cases hP : P x <;> simp [indicator, hP]

/-- Exact natural-number balance expressing removal of the start and
insertion of the endpoint in the anchor's codegree with `b`. -/
theorem codegreeNat_pathSwitch_balance {k n : ℕ}
    (R : LatinRectangle k n) (a b h : Fin n)
    (hab : a ≠ b) (hah : a ≠ h) (hhb : h ≠ b)
    (start : Fin n) (hstart : Used R a start ∧ ¬ Used R h start) :
    let finish := pathEndpoint R a h hah start hstart
    codegreeNat (pathSwitch R a h hah start) a b +
        indicator (Used R b start) =
      codegreeNat R a b + indicator (Used R b finish) := by
  let finish := pathEndpoint R a h hah start hstart
  have hfinish : Used R h finish ∧ ¬ Used R a finish :=
    ⟨pathEndpoint_used_second R a h hah start hstart,
      pathEndpoint_unused_first R a h hah start hstart⟩
  have hreach := pathEndpoint_reachable R a h hah start hstart
  have hne := pathEndpoint_ne_start R a h hah start hstart
  have hsf : start ≠ finish := Ne.symm hne
  simp only [codegreeNat]
  rw [← sum_indicator_eq_indicator_at start (fun s ↦ Used R b s),
    ← sum_indicator_eq_indicator_at finish (fun s ↦ Used R b s),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [show Used (pathSwitch R a h hah start) a s ↔
      (Used R a s ∧ s ≠ start) ∨ s = finish by
    exact used_pathSwitch_first_iff R a h hah start finish s
      hstart hfinish hreach]
  rw [used_pathSwitch_other_iff R a h hah start b s hab.symm hhb.symm]
  by_cases hs : s = start
  · subst s
    by_cases hb : Used R b start <;>
      simp [indicator, hstart.1, hb, hsf]
  · by_cases hf : s = finish
    · subst s
      by_cases hb : Used R b finish <;>
        simp [indicator, hfinish.2, hb, hs]
    · by_cases ha : Used R a s <;> by_cases hb : Used R b s <;>
        simp [indicator, ha, hb, hs, hf]

/-- Integer form: away from the partner `b`, the codegree increment is the
terminal incidence minus the initial incidence. -/
theorem codegreeNat_pathSwitch_delta {k n : ℕ}
    (R : LatinRectangle k n) (a b h : Fin n)
    (hab : a ≠ b) (hah : a ≠ h) (hhb : h ≠ b)
    (start : Fin n) (hstart : Used R a start ∧ ¬ Used R h start) :
    let finish := pathEndpoint R a h hah start hstart
    (codegreeNat (pathSwitch R a h hah start) a b : ℤ) -
        codegreeNat R a b =
      (indicator (Used R b finish) : ℤ) -
        indicator (Used R b start) := by
  have hbal := codegreeNat_pathSwitch_balance R a b h hab hah hhb start hstart
  omega

/-- When the chosen partner is `b`, both column sets exchange their endpoints
and their intersection is unchanged. -/
theorem codegreeNat_pathSwitch_partner {k n : ℕ}
    (R : LatinRectangle k n) (a h : Fin n) (hah : a ≠ h)
    (start : Fin n) (hstart : Used R a start ∧ ¬ Used R h start) :
    codegreeNat (pathSwitch R a h hah start) a h =
      codegreeNat R a h := by
  let finish := pathEndpoint R a h hah start hstart
  have hfinish : Used R h finish ∧ ¬ Used R a finish :=
    ⟨pathEndpoint_used_second R a h hah start hstart,
      pathEndpoint_unused_first R a h hah start hstart⟩
  have hreach := pathEndpoint_reachable R a h hah start hstart
  have hne := pathEndpoint_ne_start R a h hah start hstart
  have hsf : start ≠ finish := Ne.symm hne
  simp only [codegreeNat]
  apply Finset.sum_congr rfl
  intro s _
  rw [show Used (pathSwitch R a h hah start) a s ↔
      (Used R a s ∧ s ≠ start) ∨ s = finish by
    exact used_pathSwitch_first_iff R a h hah start finish s
      hstart hfinish hreach]
  rw [show Used (pathSwitch R a h hah start) h s ↔
      (Used R h s ∧ s ≠ finish) ∨ s = start by
    exact used_pathSwitch_second_iff R a h hah start finish s
      hstart hfinish hreach]
  by_cases hs : s = start
  · subst s
    simp [indicator, hstart.1, hstart.2, hsf]
  · by_cases hf : s = finish
    · subst s
      simp [indicator, hfinish.1, hfinish.2, hs]
    · by_cases ha : Used R a s <;> by_cases hh : Used R h s <;>
        simp [indicator, ha, hh, hs, hf]

/-! ## Conditional regression -/

/-- Sum of codegree increments over all anchored decorations of a fixed
rectangle. -/
noncomputable def conditionalCodegreeDeltaSum {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℤ :=
  ∑ H : ↥(Finset.univ.erase a),
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    ∑ x : PathStartAt R a h,
      ((codegreeNat (pathSwitch R a h hah x.1) a b : ℤ) -
        codegreeNat R a b)

theorem negativeEndpointIncidence_attach {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) :
    negativeEndpointIncidence R a b =
      ∑ H : ↥(Finset.univ.erase a),
        ∑ x : PathStartAt R a H.1,
          indicator (Used R b x.1 ∧ H.1 ≠ b) := by
  rw [negativeEndpointIncidence]
  symm
  simpa only [Finset.attach_eq_univ] using
    (Finset.sum_attach (Finset.univ.erase a)
      (fun h ↦ ∑ x : PathStartAt R a h,
        indicator (Used R b x.1 ∧ h ≠ b)))

/-- The conditional increment numerator is positive incidences minus
negative incidences. -/
theorem conditionalCodegreeDeltaSum_eq_incidence {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSum R a b =
      (positiveEndpointIncidence R a b : ℤ) -
        negativeEndpointIncidence R a b := by
  classical
  have hpoint : ∀ (H : ↥(Finset.univ.erase a))
      (x : PathStartAt R a H.1),
      ((codegreeNat (pathSwitch R a H.1
          (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
        codegreeNat R a b) =
      (indicator (H.1 ≠ b ∧
          Used R b ((pathEndpointEquiv R a H.1
            (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ) -
        indicator (Used R b x.1 ∧ H.1 ≠ b) := by
    intro H x
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    by_cases hhb : h ≠ b
    · simpa [h, hah, pathEndpointEquiv, indicator, hhb, and_comm] using
        codegreeNat_pathSwitch_delta R a b h hab hah hhb x.1 x.2
    · have heq : h = b := Classical.not_not.mp hhb
      have hz := codegreeNat_pathSwitch_partner R a h hah x.1 x.2
      have hz' : codegreeNat (pathSwitch R a h hah x.1) a b =
          codegreeNat R a b := by
        simpa only [heq] using hz
      simp [h, hhb, hz', indicator]
  have hpos : (positiveEndpointIncidence R a b : ℤ) =
      ∑ H : ↥(Finset.univ.erase a),
        ∑ x : PathStartAt R a H.1,
          (indicator (H.1 ≠ b ∧
            Used R b ((pathEndpointEquiv R a H.1
              (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ) := by
    rw [positiveEndpointIncidence]
    push_cast
    rfl
  have hnegNat := negativeEndpointIncidence_attach R a b
  have hneg := congrArg (fun z : ℕ ↦ (z : ℤ)) hnegNat
  push_cast at hneg
  rw [conditionalCodegreeDeltaSum]
  calc
    (∑ H : ↥(Finset.univ.erase a),
        ∑ x : PathStartAt R a H.1,
          ((codegreeNat (pathSwitch R a H.1
            (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
              codegreeNat R a b)) =
        ∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            ((indicator (H.1 ≠ b ∧
              Used R b ((pathEndpointEquiv R a H.1
                (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ) -
              indicator (Used R b x.1 ∧ H.1 ≠ b)) := by
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro x _
      exact hpoint H x
    _ = (∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            (indicator (H.1 ≠ b ∧
              Used R b ((pathEndpointEquiv R a H.1
                (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ)) -
        ∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            (indicator (Used R b x.1 ∧ H.1 ≠ b) : ℤ) := by
      simp only [Finset.sum_sub_distrib]
    _ = (positiveEndpointIncidence R a b : ℤ) -
        negativeEndpointIncidence R a b := by
      rw [← hpos, ← hneg]

/-- Exact integral form of the paper's conditional regression numerator. -/
theorem conditionalCodegreeDeltaSum_eq {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSum R a b =
      (k : ℤ) * (k - 1) - (codegreeNat R a b : ℤ) * (n - 1) := by
  rw [conditionalCodegreeDeltaSum_eq_incidence R a b hab,
    positiveEndpointIncidence_eq R a b hab,
    negativeEndpointIncidence_eq R a b]
  have hd := codegreeNat_add_difference R a b
  have hkn : k ≤ n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i ↦ R.row i a)
        (rowAtColumn_injective R a)
  have hZle : codegreeNat R a b ≤ k := by omega
  by_cases hk : k = 0
  · subst k
    have hZ0 : codegreeNat R a b = 0 := by omega
    simp [hZ0]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    push_cast [Nat.cast_sub hZle, Nat.cast_sub hk1, Nat.cast_sub hkn]
    ring

/-- The conditional average increment under the uniform anchored decoration. -/
noncomputable def conditionalCodegreeDeltaAverage {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℝ :=
  (conditionalCodegreeDeltaSum R a b : ℝ) /
    ((k : ℝ) * (n - k : ℕ))

/-- Proposition 6.4: exact conditional codegree regression. -/
theorem exact_codegree_regression {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaAverage R a b =
      -((n - 1 : ℕ) : ℝ) / ((k : ℝ) * (n - k : ℕ)) *
        (codegree R a b -
          (k : ℝ) * (k - 1 : ℕ) / (n - 1 : ℕ)) := by
  rw [conditionalCodegreeDeltaAverage,
    conditionalCodegreeDeltaSum_eq R a b hab]
  push_cast
  rw [← codegreeNat_cast R a b]
  have hn1 : 1 ≤ n := hk.trans hkn.le
  rw [Nat.cast_sub hkn.le, Nat.cast_sub hk, Nat.cast_sub hn1]
  have hk0 : k ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hdR : ((n : ℝ) - k) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hkn.ne')
  have hn0 : n ≠ 1 := by omega
  have hnR : ((n : ℝ) - 1) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hn0)
  field_simp [hkR, hdR, hnR]
  ring

/-! ## Global mean from exchangeability -/

/-- A fixed-rectangle decoration is equivalently a partner from
`univ.erase a` together with a start for that partner. -/
def anchoredDecorationSigmaEquiv {k n : ℕ} (R : LatinRectangle k n)
    (a : Fin n) :
    AnchoredDecoration R a ≃
      Σ H : ↥(Finset.univ.erase a), PathStartAt R a H.1 where
  toFun d :=
    ⟨⟨d.1.1, Finset.mem_erase.mpr ⟨d.2.1, Finset.mem_univ d.1.1⟩⟩,
      ⟨d.1.2, d.2.2⟩⟩
  invFun d :=
    ⟨(d.1.1, d.2.1),
      Finset.ne_of_mem_erase d.1.2, d.2.2⟩
  left_inv d := by
    apply Subtype.ext
    rfl
  right_inv d := by
    apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl)

/-- The global decorated space is the sigma type of rectangles and their
fixed-rectangle decorations. -/
def decoratedStateSigmaEquiv (k n : ℕ) (a : Fin n) :
    DecoratedState k n a ≃
      Σ R : LatinRectangle k n, AnchoredDecoration R a where
  toFun X := ⟨X.1.1, ⟨X.1.2, X.2⟩⟩
  invFun X := ⟨(X.1, X.2.1), X.2.2⟩
  left_inv X := by
    apply Subtype.ext
    rfl
  right_inv X := by
    apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl)

noncomputable def decorationSwitchRectangle {k n : ℕ}
    (R : LatinRectangle k n) (a : Fin n) (d : AnchoredDecoration R a) :
    LatinRectangle k n :=
  pathSwitch R a d.1.1 d.2.1.symm d.1.2

theorem conditionalCodegreeDeltaSum_eq_decoration_sum {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) :
    conditionalCodegreeDeltaSum R a b =
      ∑ d : AnchoredDecoration R a,
        ((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
          codegreeNat R a b) := by
  classical
  rw [conditionalCodegreeDeltaSum]
  symm
  calc
    (∑ d : AnchoredDecoration R a,
        ((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
          codegreeNat R a b)) =
        ∑ z : (Σ H : ↥(Finset.univ.erase a), PathStartAt R a H.1),
          ((codegreeNat (pathSwitch R a z.1.1
            (Finset.ne_of_mem_erase z.1.2).symm z.2.1) a b : ℤ) -
              codegreeNat R a b) := by
      apply Fintype.sum_equiv (anchoredDecorationSigmaEquiv R a)
      intro d
      rfl
    _ = ∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            ((codegreeNat (pathSwitch R a H.1
              (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
                codegreeNat R a b) := by
      exact Fintype.sum_sigma _

theorem totalCodegreeDeltaSum_zero {k n : ℕ} (a b : Fin n) :
    (∑ X : DecoratedState k n a,
      ((codegreeNat (decoratedSwitch a X).1.1 a b : ℤ) -
        codegreeNat X.1.1 a b)) = 0 := by
  have hexchange := decoratedSwitch_pair_sum_comm a
    (fun R S : LatinRectangle k n ↦ (codegreeNat S a b : ℤ))
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hexchange

theorem totalCodegreeDeltaSum_eq_conditional {k n : ℕ} (a b : Fin n) :
    (∑ X : DecoratedState k n a,
      ((codegreeNat (decoratedSwitch a X).1.1 a b : ℤ) -
        codegreeNat X.1.1 a b)) =
      ∑ R : LatinRectangle k n, conditionalCodegreeDeltaSum R a b := by
  classical
  simp_rw [conditionalCodegreeDeltaSum_eq_decoration_sum]
  calc
    (∑ X : DecoratedState k n a,
        ((codegreeNat (decoratedSwitch a X).1.1 a b : ℤ) -
          codegreeNat X.1.1 a b)) =
        ∑ z : (Σ R : LatinRectangle k n, AnchoredDecoration R a),
          ((codegreeNat (decorationSwitchRectangle z.1 a z.2) a b : ℤ) -
            codegreeNat z.1 a b) := by
      apply Fintype.sum_equiv (decoratedStateSigmaEquiv k n a)
      intro X
      rfl
    _ = ∑ R : LatinRectangle k n,
          ∑ d : AnchoredDecoration R a,
            ((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
              codegreeNat R a b) := by
      exact Fintype.sum_sigma _

/-- Exact finite-sum form of `E Z = k(k-1)/(n-1)`. -/
theorem codegree_sum_mean {k n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (n - 1 : ℤ) *
        (∑ R : LatinRectangle k n, (codegreeNat R a b : ℤ)) =
      (rectangleCount k n : ℤ) * k * (k - 1) := by
  have hzero := totalCodegreeDeltaSum_zero (k := k) (n := n) a b
  rw [totalCodegreeDeltaSum_eq_conditional a b] at hzero
  have hreg : ∀ R : LatinRectangle k n,
      conditionalCodegreeDeltaSum R a b =
        (k : ℤ) * (k - 1) - (codegreeNat R a b : ℤ) * (n - 1) :=
    fun R ↦ conditionalCodegreeDeltaSum_eq R a b hab
  simp_rw [hreg] at hzero
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul] at hzero
  have heq := sub_eq_zero.mp hzero
  calc
    (n - 1 : ℤ) * (∑ R : LatinRectangle k n,
        (codegreeNat R a b : ℤ)) =
        (∑ R : LatinRectangle k n, (codegreeNat R a b : ℤ)) *
          (n - 1) := mul_comm _ _
    _ = (Fintype.card (LatinRectangle k n) : ℤ) *
          ((k : ℤ) * (k - 1)) := heq.symm
    _ = (rectangleCount k n : ℤ) * k * (k - 1) := by
      rw [rectangleCount]
      ring

/-! ## Conditional second moment and the blocker defect -/

/-- The number of anchored path decorations for which both the initial and
terminal symbols occur in column `b`.  The partner `b` itself is omitted,
exactly as in the codegree increment formula. -/
noncomputable def blockerCount {k n : ℕ} (R : LatinRectangle k n)
    (a b : Fin n) : ℕ :=
  ∑ H : ↥(Finset.univ.erase a),
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    ∑ x : PathStartAt R a h,
      indicator (h ≠ b ∧ Used R b x.1 ∧
        Used R b ((pathEndpointEquiv R a h hah) x).1)

/-- Sum of squared codegree increments over all anchored decorations of a
fixed rectangle. -/
noncomputable def conditionalCodegreeDeltaSqSum {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℤ :=
  ∑ H : ↥(Finset.univ.erase a),
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    ∑ x : PathStartAt R a h,
      (((codegreeNat (pathSwitch R a h hah x.1) a b : ℤ) -
        codegreeNat R a b) ^ 2)

/-- Pointwise, the squared increment is the sum of its two endpoint
incidences, minus twice the event that both endpoints lie in `b`. -/
theorem conditionalCodegreeDeltaSqSum_eq_incidence {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSqSum R a b =
      (positiveEndpointIncidence R a b : ℤ) +
        negativeEndpointIncidence R a b - 2 * blockerCount R a b := by
  classical
  let pos : (H : ↥(Finset.univ.erase a)) →
      PathStartAt R a H.1 → ℤ := fun H x ↦
    (indicator (H.1 ≠ b ∧
      Used R b ((pathEndpointEquiv R a H.1
        (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ)
  let neg : (H : ↥(Finset.univ.erase a)) →
      PathStartAt R a H.1 → ℤ := fun H x ↦
    (indicator (Used R b x.1 ∧ H.1 ≠ b) : ℤ)
  let block : (H : ↥(Finset.univ.erase a)) →
      PathStartAt R a H.1 → ℤ := fun H x ↦
    (indicator (H.1 ≠ b ∧ Used R b x.1 ∧
      Used R b ((pathEndpointEquiv R a H.1
        (Finset.ne_of_mem_erase H.2).symm) x).1) : ℤ)
  have hpoint : ∀ (H : ↥(Finset.univ.erase a))
      (x : PathStartAt R a H.1),
      (((codegreeNat (pathSwitch R a H.1
          (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
        codegreeNat R a b) ^ 2) =
        pos H x + neg H x - 2 * block H x := by
    intro H x
    let h := H.1
    let hah : a ≠ h := (Finset.ne_of_mem_erase H.2).symm
    by_cases hhb : h ≠ b
    · have hdelta := codegreeNat_pathSwitch_delta R a b h hab hah hhb
          x.1 x.2
      change (((codegreeNat (pathSwitch R a h hah x.1) a b : ℤ) -
          codegreeNat R a b) ^ 2) = _
      rw [hdelta]
      by_cases hs : Used R b x.1 <;>
        by_cases hf : Used R b (pathEndpoint R a h hah x.1 x.2) <;>
        simp [pos, neg, block, h, hhb, pathEndpointEquiv,
          indicator, hs, hf]
    · have heq : h = b := Classical.not_not.mp hhb
      have hz := codegreeNat_pathSwitch_partner R a h hah x.1 x.2
      have hz' : codegreeNat (pathSwitch R a h hah x.1) a b =
          codegreeNat R a b := by simpa only [heq] using hz
      simp [pos, neg, block, h, hhb, hz', indicator]
  have hpos : (positiveEndpointIncidence R a b : ℤ) =
      ∑ H : ↥(Finset.univ.erase a), ∑ x : PathStartAt R a H.1,
        pos H x := by
    rw [positiveEndpointIncidence]
    push_cast
    rfl
  have hnegNat := negativeEndpointIncidence_attach R a b
  have hneg := congrArg (fun z : ℕ ↦ (z : ℤ)) hnegNat
  push_cast at hneg
  change (negativeEndpointIncidence R a b : ℤ) =
      ∑ H : ↥(Finset.univ.erase a), ∑ x : PathStartAt R a H.1,
        neg H x at hneg
  have hblock : (blockerCount R a b : ℤ) =
      ∑ H : ↥(Finset.univ.erase a), ∑ x : PathStartAt R a H.1,
        block H x := by
    rw [blockerCount]
    push_cast
    rfl
  rw [conditionalCodegreeDeltaSqSum]
  calc
    (∑ H : ↥(Finset.univ.erase a),
        ∑ x : PathStartAt R a H.1,
          (((codegreeNat (pathSwitch R a H.1
            (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
              codegreeNat R a b) ^ 2)) =
        ∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            (pos H x + neg H x - 2 * block H x) := by
      apply Finset.sum_congr rfl
      intro H _
      apply Finset.sum_congr rfl
      intro x _
      exact hpoint H x
    _ = (∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1, pos H x) +
        (∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1, neg H x) -
        2 * (∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1, block H x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    _ = (positiveEndpointIncidence R a b : ℤ) +
        negativeEndpointIncidence R a b - 2 * blockerCount R a b := by
      rw [← hpos, ← hneg, ← hblock]

/-- Exact conditional squared-increment numerator, including the blocker
defect. -/
theorem conditionalCodegreeDeltaSqSum_eq {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSqSum R a b =
      ((k - codegreeNat R a b) * (k - 1) : ℕ) +
        (codegreeNat R a b * (n - k) : ℕ) -
        2 * blockerCount R a b := by
  rw [conditionalCodegreeDeltaSqSum_eq_incidence R a b hab,
    positiveEndpointIncidence_eq R a b hab,
    negativeEndpointIncidence_eq R a b]

theorem conditionalCodegreeDeltaSqSum_eq_decoration_sum {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) :
    conditionalCodegreeDeltaSqSum R a b =
      ∑ d : AnchoredDecoration R a,
        (((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
          codegreeNat R a b) ^ 2) := by
  classical
  rw [conditionalCodegreeDeltaSqSum]
  symm
  calc
    (∑ d : AnchoredDecoration R a,
        (((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
          codegreeNat R a b) ^ 2)) =
        ∑ z : (Σ H : ↥(Finset.univ.erase a), PathStartAt R a H.1),
          (((codegreeNat (pathSwitch R a z.1.1
            (Finset.ne_of_mem_erase z.1.2).symm z.2.1) a b : ℤ) -
              codegreeNat R a b) ^ 2) := by
      apply Fintype.sum_equiv (anchoredDecorationSigmaEquiv R a)
      intro d
      rfl
    _ = ∑ H : ↥(Finset.univ.erase a),
          ∑ x : PathStartAt R a H.1,
            (((codegreeNat (pathSwitch R a H.1
              (Finset.ne_of_mem_erase H.2).symm x.1) a b : ℤ) -
                codegreeNat R a b) ^ 2) := by
      exact Fintype.sum_sigma _

/-- The integer numerator obtained by centering a codegree at its exact
ensemble mean. -/
noncomputable def centeredCodegreeNumerator {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) : ℤ :=
  ((n : ℤ) - 1) * (codegreeNat R a b : ℤ) -
    (k : ℤ) * ((k : ℤ) - 1)

theorem centeredCodegreeNumerator_change {k n : ℕ}
    (R S : LatinRectangle k n) (a b : Fin n) :
    centeredCodegreeNumerator S a b - centeredCodegreeNumerator R a b =
      ((n : ℤ) - 1) *
        ((codegreeNat S a b : ℤ) - codegreeNat R a b) := by
  simp only [centeredCodegreeNumerator]
  ring

/-- Exchangeability makes the total change of the squared centered
numerator vanish. -/
theorem totalCenteredCodegreeSqChange_zero {k n : ℕ} (a b : Fin n) :
    (∑ X : DecoratedState k n a,
      ((centeredCodegreeNumerator (decoratedSwitch a X).1.1 a b) ^ 2 -
        (centeredCodegreeNumerator X.1.1 a b) ^ 2)) = 0 := by
  have hexchange := decoratedSwitch_pair_sum_comm a
    (fun R S : LatinRectangle k n ↦
      (centeredCodegreeNumerator S a b) ^ 2)
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hexchange

/-- Expansion of the global squared-centered change into its linear
regression term and conditional squared-increment term. -/
theorem totalCenteredCodegreeSqChange_eq_conditional {k n : ℕ}
    (a b : Fin n) :
    (∑ X : DecoratedState k n a,
      ((centeredCodegreeNumerator (decoratedSwitch a X).1.1 a b) ^ 2 -
        (centeredCodegreeNumerator X.1.1 a b) ^ 2)) =
      ∑ R : LatinRectangle k n,
        (2 * ((n : ℤ) - 1) * centeredCodegreeNumerator R a b *
            conditionalCodegreeDeltaSum R a b +
          ((n : ℤ) - 1) ^ 2 *
            conditionalCodegreeDeltaSqSum R a b) := by
  classical
  simp_rw [conditionalCodegreeDeltaSum_eq_decoration_sum,
    conditionalCodegreeDeltaSqSum_eq_decoration_sum]
  calc
    (∑ X : DecoratedState k n a,
        ((centeredCodegreeNumerator (decoratedSwitch a X).1.1 a b) ^ 2 -
          (centeredCodegreeNumerator X.1.1 a b) ^ 2)) =
        ∑ z : (Σ R : LatinRectangle k n, AnchoredDecoration R a),
          ((centeredCodegreeNumerator
              (decorationSwitchRectangle z.1 a z.2) a b) ^ 2 -
            (centeredCodegreeNumerator z.1 a b) ^ 2) := by
      apply Fintype.sum_equiv (decoratedStateSigmaEquiv k n a)
      intro X
      rfl
    _ = ∑ R : LatinRectangle k n,
          ∑ d : AnchoredDecoration R a,
            ((centeredCodegreeNumerator
                (decorationSwitchRectangle R a d) a b) ^ 2 -
              (centeredCodegreeNumerator R a b) ^ 2) := by
      exact Fintype.sum_sigma _
    _ = ∑ R : LatinRectangle k n,
        (2 * ((n : ℤ) - 1) * centeredCodegreeNumerator R a b *
            (∑ d : AnchoredDecoration R a,
              ((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
                codegreeNat R a b)) +
          ((n : ℤ) - 1) ^ 2 *
            (∑ d : AnchoredDecoration R a,
              (((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
                codegreeNat R a b) ^ 2))) := by
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      have hchange := centeredCodegreeNumerator_change R
        (decorationSwitchRectangle R a d) a b
      rw [show centeredCodegreeNumerator
          (decorationSwitchRectangle R a d) a b =
          centeredCodegreeNumerator R a b +
            ((n : ℤ) - 1) *
              ((codegreeNat (decorationSwitchRectangle R a d) a b : ℤ) -
                codegreeNat R a b) by omega]
      ring

/-- The conditional regression numerator is the negative centered
codegree numerator. -/
theorem conditionalCodegreeDeltaSum_eq_neg_centered {k n : ℕ}
    (R : LatinRectangle k n) (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSum R a b =
      -centeredCodegreeNumerator R a b := by
  rw [conditionalCodegreeDeltaSum_eq R a b hab,
    centeredCodegreeNumerator]
  ring

/-- Exchangeability plus exact regression relates the centered second moment
to the total conditional squared increment. -/
theorem centeredCodegreeSqSum_eq_deltaSq {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    2 * (∑ R : LatinRectangle k n,
      (centeredCodegreeNumerator R a b) ^ 2) =
      ((n : ℤ) - 1) *
        (∑ R : LatinRectangle k n,
          conditionalCodegreeDeltaSqSum R a b) := by
  have hzero := totalCenteredCodegreeSqChange_zero (k := k) (n := n) a b
  rw [totalCenteredCodegreeSqChange_eq_conditional a b] at hzero
  simp_rw [conditionalCodegreeDeltaSum_eq_neg_centered
    (a := a) (b := b) (hab := hab)] at hzero
  have hpoint : ∀ R : LatinRectangle k n,
      2 * ((n : ℤ) - 1) * centeredCodegreeNumerator R a b *
          (-centeredCodegreeNumerator R a b) +
        ((n : ℤ) - 1) ^ 2 * conditionalCodegreeDeltaSqSum R a b =
      ((n : ℤ) - 1) *
        (((n : ℤ) - 1) * conditionalCodegreeDeltaSqSum R a b -
          2 * (centeredCodegreeNumerator R a b) ^ 2) := by
    intro R
    ring
  simp_rw [hpoint] at hzero
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hzero
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hm : (n : ℤ) - 1 ≠ 0 := by omega
  have hinner :
      ((n : ℤ) - 1) *
          (∑ R : LatinRectangle k n,
            conditionalCodegreeDeltaSqSum R a b) -
        2 * (∑ R : LatinRectangle k n,
          (centeredCodegreeNumerator R a b) ^ 2) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hm
  omega

/-- Integer-polynomial form of the conditional squared-increment formula. -/
theorem conditionalCodegreeDeltaSqSum_eq_int {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (R : LatinRectangle k n)
    (a b : Fin n) (hab : a ≠ b) :
    conditionalCodegreeDeltaSqSum R a b =
      ((k : ℤ) - codegreeNat R a b) * ((k : ℤ) - 1) +
        (codegreeNat R a b : ℤ) * ((n : ℤ) - k) -
        2 * blockerCount R a b := by
  have hknle : k ≤ n := hkn.le
  have hZle : codegreeNat R a b ≤ k := by
    have hd := codegreeNat_add_difference R a b
    omega
  rw [conditionalCodegreeDeltaSqSum_eq R a b hab]
  push_cast [Nat.cast_sub hZle, Nat.cast_sub hk, Nat.cast_sub hknle]
  rfl

/-- Summed conditional squared increments, before the final factor-two
cancellation. -/
theorem conditionalCodegreeDeltaSqSum_total {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    ((n : ℤ) - 1) *
        (∑ R : LatinRectangle k n,
          conditionalCodegreeDeltaSqSum R a b) =
      2 * (rectangleCount k n : ℤ) * k * (k - 1) * (n - k) -
        2 * ((n : ℤ) - 1) *
          (∑ R : LatinRectangle k n, (blockerCount R a b : ℤ)) := by
  let m : ℤ := (n : ℤ) - 1
  let c : ℤ := (k : ℤ) * ((k : ℤ) - 1)
  let q : ℤ := (n : ℤ) - 2 * k + 1
  let N : ℤ := rectangleCount k n
  let SZ : ℤ := ∑ R : LatinRectangle k n, (codegreeNat R a b : ℤ)
  let SB : ℤ := ∑ R : LatinRectangle k n, (blockerCount R a b : ℤ)
  have hpoint : ∀ R : LatinRectangle k n,
      conditionalCodegreeDeltaSqSum R a b =
        c + q * (codegreeNat R a b : ℤ) -
          2 * blockerCount R a b := by
    intro R
    rw [conditionalCodegreeDeltaSqSum_eq_int hk hkn R a b hab]
    simp only [c, q]
    ring
  have hcard : (Fintype.card (LatinRectangle k n) : ℤ) = N := by
    simp only [N, rectangleCount]
  have hsum :
      (∑ R : LatinRectangle k n,
        conditionalCodegreeDeltaSqSum R a b) =
        N * c + q * SZ - 2 * SB := by
    simp_rw [hpoint]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.card_univ, hcard]
  have hmean : m * SZ = N * c := by
    simpa only [m, SZ, N, c, mul_assoc] using
      codegree_sum_mean (k := k) a b hab
  rw [hsum]
  change m * (N * c + q * SZ - 2 * SB) =
    2 * N * k * (k - 1) * (n - k) - 2 * m * SB
  calc
    m * (N * c + q * SZ - 2 * SB) =
        2 * N * k * (k - 1) * (n - k) - 2 * m * SB +
          q * (m * SZ - N * c) := by
      simp only [m, c, q]
      ring
    _ = 2 * N * k * (k - 1) * (n - k) - 2 * m * SB := by
      rw [hmean]
      ring

/-- Exact centered variance numerator with the nonnegative blocker defect. -/
theorem centeredCodegree_variance_defect {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    (∑ R : LatinRectangle k n,
      (centeredCodegreeNumerator R a b) ^ 2) =
      (rectangleCount k n : ℤ) * k * (k - 1) * (n - k) -
        ((n : ℤ) - 1) *
          (∑ R : LatinRectangle k n, (blockerCount R a b : ℤ)) := by
  have hsq := centeredCodegreeSqSum_eq_deltaSq hk hkn a b hab
  have htotal := conditionalCodegreeDeltaSqSum_total hk hkn a b hab
  rw [htotal] at hsq
  have hcancel : 2 *
      ((∑ R : LatinRectangle k n,
          (centeredCodegreeNumerator R a b) ^ 2) -
        ((rectangleCount k n : ℤ) * k * (k - 1) * (n - k) -
          ((n : ℤ) - 1) *
            (∑ R : LatinRectangle k n, (blockerCount R a b : ℤ)))) = 0 := by
    calc
      2 * ((∑ R : LatinRectangle k n,
            (centeredCodegreeNumerator R a b) ^ 2) -
          ((rectangleCount k n : ℤ) * k * (k - 1) * (n - k) -
            ((n : ℤ) - 1) *
              (∑ R : LatinRectangle k n, (blockerCount R a b : ℤ)))) =
          2 * (∑ R : LatinRectangle k n,
            (centeredCodegreeNumerator R a b) ^ 2) -
            (2 * (rectangleCount k n : ℤ) * k * (k - 1) * (n - k) -
              2 * ((n : ℤ) - 1) *
                (∑ R : LatinRectangle k n,
                  (blockerCount R a b : ℤ))) := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hinner := (mul_eq_zero.mp hcancel).resolve_left
    (by norm_num : (2 : ℤ) ≠ 0)
  exact sub_eq_zero.mp hinner

/-! ## Consequence for the fourth Schatten moment -/

theorem codegree_center_eq_centeredNumerator {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (R : LatinRectangle k n)
    (a b : Fin n) :
    (codegree R a b - meanCodegree k n) ^ 2 =
      ((centeredCodegreeNumerator R a b : ℤ) : ℝ) ^ 2 /
        ((n : ℝ) - 1) ^ 2 := by
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn1
  have hm : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [← codegreeNat_cast R a b, meanCodegree,
    centeredCodegreeNumerator]
  push_cast
  field_simp [hm]

/-- Real finite-sum form of the exact variance defect for one ordered pair
of distinct columns. -/
theorem codegree_centered_sq_sum_variance_defect {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    (∑ R : LatinRectangle k n,
      (codegree R a b - meanCodegree k n) ^ 2) =
      (rectangleCount k n : ℝ) * k * (k - 1) * (n - k) /
          ((n : ℝ) - 1) ^ 2 -
        (∑ R : LatinRectangle k n, (blockerCount R a b : ℝ)) /
          ((n : ℝ) - 1) := by
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn1
  have hm : (n : ℝ) - 1 ≠ 0 := by linarith
  have hvar := centeredCodegree_variance_defect hk hkn a b hab
  have hvarR := congrArg (fun z : ℤ ↦ (z : ℝ)) hvar
  push_cast at hvarR
  simp_rw [codegree_center_eq_centeredNumerator hk hkn]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  rw [hvarR]
  field_simp [hm]

/-- Exact ensemble sum of the fourth Schatten moment.  Summing the blocker
over all ordered anchor--comparison pairs avoids any appeal to an informal
column-exchangeability argument. -/
theorem trace_gram_sq_total_variance_defect {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (∑ R : LatinRectangle k n,
      Matrix.trace (centeredGram R * centeredGram R)) =
      (rectangleCount k n : ℝ) *
          ((n : ℝ) * k * (k - 1) * (n - k) +
            (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) -
        (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          ∑ R : LatinRectangle k n, (blockerCount R a b : ℝ)) /
            ((n : ℝ) - 1) := by
  classical
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn1
  have hm : (n : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [trace_gram_sq_codegree_identity hn1]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_comm]
  calc
    (∑ a : Fin n,
        ∑ R : LatinRectangle k n,
          ∑ b ∈ Finset.univ.erase a,
            (codegree R a b - meanCodegree k n) ^ 2) +
        (rectangleCount k n : ℝ) *
          ((k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 / ((n : ℝ) - 1)) =
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ R : LatinRectangle k n,
          (codegree R a b - meanCodegree k n) ^ 2) +
        (rectangleCount k n : ℝ) *
          ((k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 / ((n : ℝ) - 1)) := by
      apply congrArg (fun z : ℝ ↦ z +
        (rectangleCount k n : ℝ) * ((k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 /
          ((n : ℝ) - 1)))
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
          ((rectangleCount k n : ℝ) * k * (k - 1) * (n - k) /
              ((n : ℝ) - 1) ^ 2 -
            (∑ R : LatinRectangle k n,
              (blockerCount R a b : ℝ)) / ((n : ℝ) - 1))) +
        (rectangleCount k n : ℝ) *
          ((k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 / ((n : ℝ) - 1)) := by
      apply congrArg (fun z : ℝ ↦ z +
        (rectangleCount k n : ℝ) * ((k : ℝ) ^ 2 * ((n : ℝ) - k) ^ 2 /
          ((n : ℝ) - 1)))
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b hb
      exact codegree_centered_sq_sum_variance_defect hk hkn a b
        (Finset.ne_of_mem_erase hb).symm
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      simp_rw [div_eq_mul_inv]
      simp only [← Finset.sum_mul]
      push_cast [Nat.cast_sub hn1.le]
      field_simp [hm]
      ring

/-- The paper's fourth-moment upper bound in finite-sum form. -/
theorem trace_gram_sq_total_le {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (∑ R : LatinRectangle k n,
      Matrix.trace (centeredGram R * centeredGram R)) ≤
      (rectangleCount k n : ℝ) *
        ((n : ℝ) * k * (k - 1) * (n - k) +
          (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) := by
  rw [trace_gram_sq_total_variance_defect hk hkn]
  have hn1 : 1 < n := lt_of_le_of_lt hk hkn
  have hn1R : (1 : ℝ) < n := by exact_mod_cast hn1
  have hm : 0 < (n : ℝ) - 1 := sub_pos.mpr hn1R
  have hblock : 0 ≤
      (∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        ∑ R : LatinRectangle k n, (blockerCount R a b : ℝ)) /
          ((n : ℝ) - 1) := div_nonneg (by positivity) hm.le
  linarith

/-- Proposition 4.3 in literal uniform-expectation form. -/
theorem codegree_variance_defect {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (a b : Fin n) (hab : a ≠ b) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      (codegree R a b - meanCodegree k n) ^ 2) =
      (k : ℝ) * (k - 1) * (n - k) / ((n : ℝ) - 1) ^ 2 -
        rectangleAverage (fun R : LatinRectangle k n ↦
          (blockerCount R a b : ℝ)) / ((n : ℝ) - 1) := by
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (rectangleCount k n : ℝ) ≠ 0 := by
    exact_mod_cast hcountNat.ne'
  have hsum := codegree_centered_sq_sum_variance_defect hk hkn a b hab
  rw [rectangleAverage, rectangleAverage]
  rw [hsum]
  field_simp [hcount]

/-- Corollary 5.2, as an exact finite uniform-average bound. -/
theorem average_trace_gram_sq_le {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    rectangleAverage (fun R : LatinRectangle k n ↦
      Matrix.trace (centeredGram R * centeredGram R)) ≤
      ((n : ℝ) * k * (k - 1) * (n - k) +
        (k : ℝ) ^ 2 * (n - k) ^ 2) / ((n : ℝ) - 1) := by
  have hcountNat := rectangleCount_pos_of_le hkn.le
  have hcount : (0 : ℝ) < rectangleCount k n := by exact_mod_cast hcountNat
  rw [rectangleAverage]
  apply (div_le_iff₀ hcount).2
  have hsum := trace_gram_sq_total_le hk hkn
  convert hsum using 1
  all_goals ring

end LatinRectangles
