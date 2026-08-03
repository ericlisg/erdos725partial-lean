import LatinRectangles.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Exact normalizations and telescoping identities

This file contains the finite algebra in Sections 1 and 7 of the paper.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The real falling factorial `(n)_k`. -/
noncomputable def fallingReal (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)

/-- The real harmonic number `H_n`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)

@[simp] theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + (1 : ℝ) / (n + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

/-- A tail of reciprocal integers, in the indexing used by the one-row
extension factors. -/
noncomputable def reciprocalTail (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, (1 : ℝ) / (n - m : ℕ)

theorem reciprocalTail_eq_harmonic_sub {n k : ℕ} (hkn : k ≤ n) :
    reciprocalTail n k = harmonicReal n - harmonicReal (n - k) := by
  induction k with
  | zero => simp [reciprocalTail]
  | succ k ih =>
      have hk : k ≤ n := le_trans (Nat.le_succ k) hkn
      have hklt : k < n := Nat.lt_of_succ_le hkn
      rw [reciprocalTail, Finset.sum_range_succ, ← reciprocalTail]
      rw [ih hk]
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have hrec := harmonicReal_succ (n - (k + 1))
      rw [hsub] at hrec
      rw [hrec]
      have hcast : (((n - (k + 1) : ℕ) : ℝ) + 1) = (n - k : ℕ) := by
        exact_mod_cast hsub
      rw [hcast]
      ring

/-- Equation (7.2), first in tail-sum form. -/
theorem quotient_sum_eq_tail {n k : ℕ} (hkn : k < n) :
    ∑ m ∈ Finset.range k, (m : ℝ) / (n - m : ℕ) =
      (n : ℝ) * reciprocalTail n k - k := by
  calc
    (∑ m ∈ Finset.range k, (m : ℝ) / (n - m : ℕ)) =
      ∑ m ∈ Finset.range k, ((n : ℝ) / (n - m : ℕ) - 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt_k := Finset.mem_range.mp hm
        have hm_lt_n := lt_trans hm_lt_k hkn
        have hle : m ≤ n := hm_lt_n.le
        have hdNat : 0 < n - m := Nat.sub_pos_of_lt hm_lt_n
        have hd : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
        rw [Nat.cast_sub hle]
        have hd' : (n : ℝ) - m ≠ 0 := by
          rw [← Nat.cast_sub hle]
          exact hd
        field_simp [hd']
        ring
    _ = (n : ℝ) * reciprocalTail n k - k := by
      rw [Finset.sum_sub_distrib]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      simp [reciprocalTail, div_eq_mul_inv]

/-- Equation (7.2) in the paper's harmonic-number form. -/
theorem quotient_sum_eq_harmonic {n k : ℕ} (hkn : k < n) :
    ∑ m ∈ Finset.range k, (m : ℝ) / (n - m : ℕ) =
      (n : ℝ) * (harmonicReal n - harmonicReal (n - k)) - k := by
  rw [quotient_sum_eq_tail hkn, reciprocalTail_eq_harmonic_sub hkn.le]

/-- The elementary falling-factorial product in equation (7.1). -/
theorem falling_ratio_product {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∏ m ∈ Finset.range k, (1 - (m : ℝ) / n) =
      fallingReal n k / (n : ℝ) ^ k := by
  rw [fallingReal]
  calc
    (∏ m ∈ Finset.range k, (1 - (m : ℝ) / n)) =
        ∏ m ∈ Finset.range k, (((n - m : ℕ) : ℝ) / n) := by
      apply Finset.prod_congr rfl
      intro m hm
      have hmn : m ≤ n := le_trans (Finset.mem_range.mp hm).le hkn
      rw [Nat.cast_sub hmn]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hnR]
    _ = (∏ m ∈ Finset.range k, ((n - m : ℕ) : ℝ)) /
        (∏ _m ∈ Finset.range k, (n : ℝ)) := by
      exact Finset.prod_div_distrib (s := Finset.range k)
        (fun m ↦ ((n - m : ℕ) : ℝ)) (fun _m ↦ (n : ℝ))
    _ = (∏ m ∈ Finset.range k, ((n - m : ℕ) : ℝ)) / (n : ℝ) ^ k := by
      simp

/-- Equation (7.1), the exact product of the factorial and power pieces of
the one-row factors. -/
theorem factorial_power_product {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∏ m ∈ Finset.range k,
      (((n.factorial : ℕ) : ℝ) * (1 - (m : ℝ) / n) ^ n) =
    ((n.factorial : ℕ) : ℝ) ^ k *
      (fallingReal n k / (n : ℝ) ^ k) ^ n := by
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  congr 1
  rw [Finset.prod_pow, falling_ratio_product hn hkn]

/-- The refined normalization `Atilde_{k,n}`. -/
noncomputable def refinedNormalization (k n : ℕ) : ℝ :=
  ((n.factorial : ℕ) : ℝ) ^ k *
    (fallingReal n k / (n : ℝ) ^ k) ^ n *
    Real.exp ((1 / 2 : ℝ) *
      ((n : ℝ) * (harmonicReal n - harmonicReal (n - k)) - k))

/-- The paper's one-row main factor `B_{m,n}`. -/
noncomputable def oneRowFactor (m n : ℕ) : ℝ :=
  ((n.factorial : ℕ) : ℝ) * (1 - (m : ℝ) / n) ^ n *
    Real.exp ((m : ℝ) / (2 * (n - m : ℕ)))

theorem oneRowFactor_pos {m n : ℕ} (hmn : m < n) :
    0 < oneRowFactor m n := by
  have hn : (0 : ℝ) < n := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le m) hmn
  have hbase : 0 < 1 - (m : ℝ) / n := by
    rw [sub_pos, div_lt_one hn]
    exact_mod_cast hmn
  simp only [oneRowFactor]
  positivity

/-- The exact product of the one-row main factors is the refined
normalization. -/
theorem oneRowFactor_product {n k : ℕ} (hkn : k < n) :
    ∏ m ∈ Finset.range k, oneRowFactor m n = refinedNormalization k n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hexponent :
      ∑ m ∈ Finset.range k, (m : ℝ) / (2 * (n - m : ℕ)) =
        (1 / 2 : ℝ) *
          ((n : ℝ) * (harmonicReal n - harmonicReal (n - k)) - k) := by
    calc
      (∑ m ∈ Finset.range k, (m : ℝ) / (2 * (n - m : ℕ))) =
          (1 / 2 : ℝ) *
            ∑ m ∈ Finset.range k, (m : ℝ) / (n - m : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm_lt_n := lt_trans (Finset.mem_range.mp hm) hkn
        have hdNat : 0 < n - m := Nat.sub_pos_of_lt hm_lt_n
        have hd : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
        field_simp [hd]
      _ = _ := by rw [quotient_sum_eq_harmonic hkn]
  simp only [oneRowFactor]
  rw [Finset.prod_mul_distrib, factorial_power_product hn hkn.le]
  rw [← Real.exp_sum]
  rw [hexponent]
  rfl

/-- The logarithmic telescoping sum whose value is `log(n/(n-k))`. -/
noncomputable def logarithmicTail (n k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k,
    Real.log (((n - m : ℕ) : ℝ) / (n - m - 1 : ℕ))

theorem logarithmicTail_eq_log_ratio {n k : ℕ} (hkn : k < n) :
    logarithmicTail n k = Real.log ((n : ℝ) / (n - k : ℕ)) := by
  induction k with
  | zero => simp [logarithmicTail]
  | succ k ih =>
      have hklt : k < n := lt_trans (Nat.lt_succ_self k) hkn
      have hd1 : 0 < n - k := Nat.sub_pos_of_lt hklt
      have hd2 : 0 < n - k - 1 := by omega
      have hd1R : (((n - k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hd1.ne'
      have hd2R : (((n - k - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hd2.ne'
      have hn : (n : ℝ) ≠ 0 := by
        exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hklt).ne'
      rw [logarithmicTail, Finset.sum_range_succ, ← logarithmicTail,
        ih hklt]
      rw [← Real.log_mul (div_ne_zero hn hd1R) (div_ne_zero hd1R hd2R)]
      congr 1
      have hsub : n - (k + 1) = n - k - 1 := by omega
      rw [hsub]
      field_simp [hn, hd1R, hd2R]

/-- The elementary one-interval comparison between a logarithm and the two
endpoint reciprocal sums. -/
theorem reciprocal_log_step_bounds (j : ℕ) (hj : 2 ≤ j) :
    0 ≤ Real.log ((j : ℝ) / (j - 1 : ℕ)) - (1 : ℝ) / j ∧
      Real.log ((j : ℝ) / (j - 1 : ℕ)) - (1 : ℝ) / j ≤
        (1 : ℝ) / (j - 1 : ℕ) - (1 : ℝ) / j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hj)
  have hj1 : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hx : (0 : ℝ) < (j : ℝ) / (j - 1 : ℕ) := div_pos hj0 hj1
  have hlower := Real.one_sub_inv_le_log_of_pos hx
  have hupper := Real.log_le_sub_one_of_pos hx
  have hjne : (j : ℝ) ≠ 0 := hj0.ne'
  have hj1ne : ((j - 1 : ℕ) : ℝ) ≠ 0 := hj1.ne'
  have hjcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hjminus : (j : ℝ) - 1 ≠ 0 := by
    rw [← hjcast]
    exact hj1ne
  have hinv : 1 - ((j : ℝ) / (j - 1 : ℕ))⁻¹ = (1 : ℝ) / j := by
    rw [hjcast]
    field_simp [hjne, hjminus]
    ring
  have hsub : (j : ℝ) / (j - 1 : ℕ) - 1 =
      (1 : ℝ) / (j - 1 : ℕ) := by
    rw [hjcast]
    field_simp [hjne, hjminus]
    ring
  rw [hinv] at hlower
  rw [hsub] at hupper
  constructor
  · linarith
  · linarith

/-- The upper-endpoint errors telescope exactly. -/
theorem reciprocal_step_error_sum {n k : ℕ} (hkn : k < n) :
    ∑ m ∈ Finset.range k,
      ((1 : ℝ) / (n - m - 1 : ℕ) - (1 : ℝ) / (n - m : ℕ)) =
        (1 : ℝ) / (n - k : ℕ) - (1 : ℝ) / n := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hklt : k < n := lt_trans (Nat.lt_succ_self k) hkn
      rw [Finset.sum_range_succ, ih hklt]
      have hsub : n - (k + 1) = n - k - 1 := by omega
      rw [hsub]
      ring

/-- Equation (7.4): the harmonic tail differs from its logarithmic integral
by at most the endpoint reciprocal difference. -/
theorem harmonic_integral_bound {n k : ℕ} (hkn : k < n) :
    0 ≤ Real.log ((n : ℝ) / (n - k : ℕ)) -
        (harmonicReal n - harmonicReal (n - k)) ∧
      Real.log ((n : ℝ) / (n - k : ℕ)) -
          (harmonicReal n - harmonicReal (n - k)) ≤
        (1 : ℝ) / (n - k : ℕ) - (1 : ℝ) / n := by
  have hpoint : ∀ m ∈ Finset.range k,
      0 ≤ Real.log (((n - m : ℕ) : ℝ) / (n - m - 1 : ℕ)) -
          (1 : ℝ) / (n - m : ℕ) ∧
        Real.log (((n - m : ℕ) : ℝ) / (n - m - 1 : ℕ)) -
            (1 : ℝ) / (n - m : ℕ) ≤
          (1 : ℝ) / (n - m - 1 : ℕ) -
            (1 : ℝ) / (n - m : ℕ) := by
    intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    have hm_succ_le : m + 1 ≤ k := hmk
    have hm_succ_lt : m + 1 < n := lt_of_le_of_lt hm_succ_le hkn
    have hsuccsucc : Nat.succ (m + 1) ≤ n :=
      Nat.succ_le_iff.mpr hm_succ_lt
    have htwoadd : 2 + m ≤ n := by
      simpa [Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hsuccsucc
    have hj : 2 ≤ n - m := Nat.le_sub_of_add_le htwoadd
    exact reciprocal_log_step_bounds (n - m) hj
  have hlower : 0 ≤ ∑ m ∈ Finset.range k,
      (Real.log (((n - m : ℕ) : ℝ) / (n - m - 1 : ℕ)) -
        (1 : ℝ) / (n - m : ℕ)) := by
    apply Finset.sum_nonneg
    intro m hm
    exact (hpoint m hm).1
  have hupper : (∑ m ∈ Finset.range k,
      (Real.log (((n - m : ℕ) : ℝ) / (n - m - 1 : ℕ)) -
        (1 : ℝ) / (n - m : ℕ))) ≤
      ∑ m ∈ Finset.range k,
        ((1 : ℝ) / (n - m - 1 : ℕ) -
          (1 : ℝ) / (n - m : ℕ)) := by
    apply Finset.sum_le_sum
    intro m hm
    exact (hpoint m hm).2
  rw [Finset.sum_sub_distrib] at hlower hupper
  change 0 ≤ logarithmicTail n k - reciprocalTail n k at hlower
  change logarithmicTail n k - reciprocalTail n k ≤ _ at hupper
  rw [logarithmicTail_eq_log_ratio hkn,
    reciprocalTail_eq_harmonic_sub hkn.le] at hlower hupper
  rw [reciprocal_step_error_sum hkn] at hupper
  exact ⟨hlower, hupper⟩

/-- The coarser normalization `A_{k,n}`, written with an exponential so its
real-valued meaning is explicit. -/
noncomputable def coarseNormalization (k n : ℕ) : ℝ :=
  ((n.factorial : ℕ) : ℝ) ^ k *
    (fallingReal n k / (n : ℝ) ^ k) ^ n *
    Real.exp (-(n : ℝ) / 2 * Real.log (1 - (k : ℝ) / n) - (k : ℝ) / 2)

theorem refinedNormalization_pos {n k : ℕ} (hkn : k < n) :
    0 < refinedNormalization k n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hfall : 0 < fallingReal n k := by
    rw [fallingReal]
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast Nat.sub_pos_of_lt (lt_trans (Finset.mem_range.mp hj) hkn)
  simp only [refinedNormalization]
  positivity

theorem coarseNormalization_pos {n k : ℕ} (hkn : k < n) :
    0 < coarseNormalization k n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hfall : 0 < fallingReal n k := by
    rw [fallingReal]
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast Nat.sub_pos_of_lt (lt_trans (Finset.mem_range.mp hj) hkn)
  simp only [coarseNormalization]
  positivity

/-- Exact logarithmic comparison between the two normalizations. -/
theorem log_refined_div_coarse {n k : ℕ} (hkn : k < n) :
    Real.log (refinedNormalization k n / coarseNormalization k n) =
      -(n : ℝ) / 2 *
        (Real.log ((n : ℝ) / (n - k : ℕ)) -
          (harmonicReal n - harmonicReal (n - k))) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hkn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  rw [Real.log_div (refinedNormalization_pos hkn).ne'
    (coarseNormalization_pos hkn).ne']
  simp only [refinedNormalization, coarseNormalization]
  let base : ℝ := ((n.factorial : ℕ) : ℝ) ^ k *
    (fallingReal n k / (n : ℝ) ^ k) ^ n
  have hbase : 0 < base := by
    dsimp only [base]
    have hfall : 0 < fallingReal n k := by
      rw [fallingReal]
      apply Finset.prod_pos
      intro j hj
      exact_mod_cast Nat.sub_pos_of_lt (lt_trans (Finset.mem_range.mp hj) hkn)
    positivity
  rw [show
      ((n.factorial : ℕ) : ℝ) ^ k *
          (fallingReal n k / (n : ℝ) ^ k) ^ n *
            Real.exp ((1 / 2 : ℝ) *
              ((n : ℝ) * (harmonicReal n - harmonicReal (n - k)) - k)) =
        base * Real.exp ((1 / 2 : ℝ) *
          ((n : ℝ) * (harmonicReal n - harmonicReal (n - k)) - k)) by rfl]
  rw [show
      ((n.factorial : ℕ) : ℝ) ^ k *
          (fallingReal n k / (n : ℝ) ^ k) ^ n *
            Real.exp (-(n : ℝ) / 2 * Real.log (1 - (k : ℝ) / n) -
              (k : ℝ) / 2) =
        base * Real.exp (-(n : ℝ) / 2 * Real.log (1 - (k : ℝ) / n) -
          (k : ℝ) / 2) by rfl]
  rw [Real.log_mul hbase.ne' (Real.exp_ne_zero _),
    Real.log_mul hbase.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  have hone : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hkn.le]
    field_simp [hnR]
  rw [hone, Real.log_div hd.ne' hnR]
  rw [Real.log_div hnR hd.ne']
  ring

/-- The paper's absolute comparison bound
`|log(Atilde/A)| ≤ k/(2(n-k))`. -/
theorem abs_log_refined_div_coarse_le {n k : ℕ} (hkn : k < n) :
    |Real.log (refinedNormalization k n / coarseNormalization k n)| ≤
      (k : ℝ) / (2 * (n - k : ℕ)) := by
  rw [log_refined_div_coarse hkn]
  have hgap := harmonic_integral_bound hkn
  have hn : (0 : ℝ) < n := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) hkn
  have hd : (0 : ℝ) < (n - k : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hkn
  have hfactor : -(n : ℝ) / 2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) (by norm_num)
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hfactor hgap.1)]
  have hendpoint : (1 : ℝ) / (n - k : ℕ) - (1 : ℝ) / n =
      (k : ℝ) / ((n : ℝ) * (n - k : ℕ)) := by
    have hdiff : (n : ℝ) - k ≠ 0 := by
      rw [← Nat.cast_sub hkn.le]
      exact hd.ne'
    rw [Nat.cast_sub hkn.le]
    field_simp [hn.ne', hdiff]
    ring
  rw [hendpoint] at hgap
  calc
    -(-(n : ℝ) / 2 *
        (Real.log ((n : ℝ) / (n - k : ℕ)) -
          (harmonicReal n - harmonicReal (n - k)))) =
        (n : ℝ) / 2 *
          (Real.log ((n : ℝ) / (n - k : ℕ)) -
            (harmonicReal n - harmonicReal (n - k))) := by ring
    _ ≤ (n : ℝ) / 2 *
        ((k : ℝ) / ((n : ℝ) * (n - k : ℕ))) := by
      exact mul_le_mul_of_nonneg_left hgap.2 (by positivity)
    _ = (k : ℝ) / (2 * (n - k : ℕ)) := by
      field_simp [hn.ne', hd.ne']

end LatinRectangles
