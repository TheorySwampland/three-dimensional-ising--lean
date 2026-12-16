module

public import UniqueCFT.Entropy.SSA.Spectrum
public import UniqueCFT.Entropy.SSA.Scalar
import Mathlib.Tactic.Ring

/-! A variational formula for the spectral sum appearing in the derivative.

The test is quadratic in an arbitrary real matrix. In mixed eigenbases its
entries optimize independently. Restricting the test matrices to those
acting trivially on the last factor gives monotonicity under partial trace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.SSA

open Matrix
open Set

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The quadratic test, written in the original basis. -/
def objective (A S : Matrix ι ι ℝ) (t : ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  2 * (A * X).trace - ((1 - t) * (A * (Xᵀ * X)).trace + t * (S * (X * Xᵀ)).trace)

theorem objective_extend [DecidableEq τ]
    (A S : Matrix (ι × κ × τ) (ι × κ × τ) ℝ) (t : ℝ) (X : Matrix (ι × κ) (ι × κ) ℝ) :
    objective A S t (extend τ X) = objective (reduce A) (reduce S) t X := by
  simp only [objective, extend_transpose, extend_mul, trace_mul_extend]

namespace Resolution
variable [DecidableEq ι] {A S : Matrix ι ι ℝ}

/-- Coordinates in the domain basis of `A` and the range basis of `S`. -/
def coordinates (D : Resolution A) (E : Resolution S) (X : Matrix ι ι ℝ) :=
  E.Uᵀ * X * D.U

theorem coordinates_surjective (D : Resolution A) (E : Resolution S) :
    Function.Surjective (D.coordinates E) := by
  intro Y
  refine ⟨E.U * Y * D.Uᵀ, ?_⟩
  rw [coordinates, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E.left, Matrix.one_mul,
    Matrix.mul_assoc, D.left, Matrix.mul_one]

theorem trace_linear (D : Resolution A) (E : Resolution S) (X : Matrix ι ι ℝ) :
    (A * X).trace =
      ∑ i, ∑ j, D.val j * (D.overlap E i j * D.coordinates E X i j) := by
  have h : (D.overlap E)ᵀ * D.coordinates E X = D.Uᵀ * X * D.U := by
    simp only [coordinates, overlap, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E.U, E.right, Matrix.one_mul]
  rw [D.trace_mul, ← h]
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem trace_domain (D : Resolution A) (E : Resolution S) (X : Matrix ι ι ℝ) :
    (A * (Xᵀ * X)).trace = ∑ i, ∑ j, D.val j * (D.coordinates E X i j) ^ 2 := by
  have h : (D.coordinates E X)ᵀ * D.coordinates E X = D.Uᵀ * (Xᵀ * X) * D.U := by
    simp only [coordinates, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E.U, E.right, Matrix.one_mul]
  rw [D.trace_mul, ← h]
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, sq]
  exact Finset.sum_comm

theorem trace_range (D : Resolution A) (E : Resolution S) (X : Matrix ι ι ℝ) :
    (S * (X * Xᵀ)).trace = ∑ i, ∑ j, E.val i * (D.coordinates E X i j) ^ 2 := by
  have h : D.coordinates E X * (D.coordinates E X)ᵀ = E.Uᵀ * (X * Xᵀ) * E.U := by
    simp only [coordinates, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.U, D.right, Matrix.one_mul]
  rw [E.trace_mul, ← h]
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, sq]

theorem objective_eq (D : Resolution A) (E : Resolution S) (t : ℝ) (X : Matrix ι ι ℝ) :
    objective A S t X = ∑ i, ∑ j,
      (2 * D.val j * D.overlap E i j * D.coordinates E X i j -
        blend (D.val j) (E.val i) t * (D.coordinates E X i j) ^ 2) := by
  rw [objective, D.trace_linear E, D.trace_domain E, D.trace_range E]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold blend
  ring

def maximum (D : Resolution A) (E : Resolution S) (t : ℝ) :=
  ∑ i, ∑ j, peak (D.val j) (E.val i) (D.overlap E i j) t

theorem objective_le (D : Resolution A) (E : Resolution S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (X : Matrix ι ι ℝ) : objective A S t X ≤ D.maximum E t := by
  rw [D.objective_eq E, maximum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    test_le_peak (D.nonneg j) (E.nonneg i) ht _ _

theorem attained (D : Resolution A) (E : Resolution S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ X, objective A S t X = D.maximum E t := by
  obtain ⟨X, hX⟩ := D.coordinates_surjective E
    (.of fun i j => D.val j * D.overlap E i j / blend (D.val j) (E.val i) t)
  refine ⟨X, ?_⟩
  rw [D.objective_eq E, hX, maximum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    test_eq_peak (D.nonneg j) (E.nonneg i) ht _

variable [DecidableEq κ] [DecidableEq τ]

theorem maximum_reduce {B T : Matrix (ι × κ × τ) (ι × κ × τ) ℝ}
    {T' : Matrix (ι × κ) (ι × κ) ℝ} (D : Resolution B) (E : Resolution T)
    (D' : Resolution (reduce B)) (E' : Resolution T') (he : reduce T = T')
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    D'.maximum E' t ≤ D.maximum E t := by
  obtain ⟨X, hX⟩ := D'.attained E' ht
  rw [← hX, ← he, ← objective_extend]
  exact D.objective_le E ht _

end Resolution

end UniqueCFT.Entropy.SSA
end
