import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic matrix tensors

This file identifies the sum of the weights of all labelled closed walks of
a fixed positive length with the trace of the corresponding matrix power.
-/

open scoped BigOperators

namespace LatinRectangles

/-- The weight of a path from `i` to `j` through the ordered tuple `x` of
internal vertices. -/
def matrixPathProduct {R : Type*} [CommSemiring R] {n r : ℕ}
    (G : Matrix (Fin n) (Fin n) R) (i : Fin n)
    (x : Fin r → Fin n) (j : Fin n) : R :=
  ∏ q : Fin (r + 1),
    G (@Fin.cons r (fun _ ↦ Fin n) i x q)
      (@Fin.snoc r (fun _ ↦ Fin n) x j q)

theorem matrixPathProduct_cons {R : Type*} [CommSemiring R] {n r : ℕ}
    (G : Matrix (Fin n) (Fin n) R) (i k j : Fin n)
    (x : Fin r → Fin n) :
    matrixPathProduct G i (@Fin.cons r (fun _ ↦ Fin n) k x) j =
      G i k * matrixPathProduct G k x j := by
  unfold matrixPathProduct
  rw [Fin.prod_univ_succ]
  simp [← Fin.cons_snoc_eq_snoc_cons]

/-- Summing path weights over all internal vertices gives the corresponding
matrix-power entry. -/
theorem sum_matrixPathProduct_eq_pow_succ {R : Type*} [CommSemiring R]
    {n r : ℕ} (G : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (∑ x : Fin r → Fin n, matrixPathProduct G i x j) =
      (G ^ (r + 1)) i j := by
  induction r generalizing i j with
  | zero =>
      simp [matrixPathProduct, Fin.snoc_zero]
  | succ r ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin n)).sum_comp,
        Fintype.sum_prod_type]
      change (∑ k : Fin n, ∑ x : Fin r → Fin n,
        matrixPathProduct G i (@Fin.cons r (fun _ ↦ Fin n) k x) j) = _
      simp_rw [matrixPathProduct_cons, ← Finset.mul_sum, ih]
      calc
        (∑ k : Fin n, G i k * (G ^ (r + 1)) k j) =
            (G * G ^ (r + 1)) i j := by rw [Matrix.mul_apply]
        _ = (G ^ (r + 1 + 1)) i j :=
          congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i j)
            (pow_succ' G (r + 1)).symm

/-- The cyclic tensor of a positive-length square matrix is the trace of its
power.  The positivity hypothesis excludes the empty cycle, whose tensor is
`1` rather than the trace of the identity matrix. -/
theorem sum_cycleTensor_eq_trace_pow {R : Type*} [CommSemiring R]
    {n ell : ℕ} (G : Matrix (Fin n) (Fin n) R) (hell : 0 < ell) :
    (∑ b : Fin ell → Fin n,
        ∏ q : Fin ell, G (b q) (b (finRotate ell q))) =
      Matrix.trace (G ^ ell) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell ≠ 0)
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin n)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  have hcycle (i : Fin n) (x : Fin r → Fin n) :
      (∏ q : Fin (r + 1),
          G (@Fin.cons r (fun _ ↦ Fin n) i x q)
            (@Fin.cons r (fun _ ↦ Fin n) i x (finRotate (r + 1) q))) =
        matrixPathProduct G i x i := by
    unfold matrixPathProduct
    rw [Fin.snoc_eq_cons_rotate]
  simp_rw [hcycle, sum_matrixPathProduct_eq_pow_succ]
  rfl

end LatinRectangles
