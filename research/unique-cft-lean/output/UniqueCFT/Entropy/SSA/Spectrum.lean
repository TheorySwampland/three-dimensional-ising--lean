module

public import UniqueCFT.Entropy.SSA.Trace
import Mathlib.Tactic.Ring

/-! Finite spectral decompositions and joint weights.

The overlap between eigenbases of two positive matrices assigns a
nonnegative weight to each pair of eigenvectors. For a joint state and
its lifted marginal these weights have both prescribed marginals.
This also controls the zero eigenspaces at the ends of the entropy path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.SSA

open Matrix
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A choice of orthonormal eigenbasis. Retaining the choice lets us
tensor a marginal basis with the identity without sorting the spectrum. -/
structure Resolution (A : Matrix ι ι ℝ) where
  U : Matrix ι ι ℝ
  val : ι → ℝ
  nonneg (i : ι) : 0 ≤ val i
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  factor : A = U * diagonal val * Uᵀ

namespace Resolution
variable {A S : Matrix ι ι ℝ}

/-- Spectral theorem with the eigenvalue indexing used by `entropy_eq`. -/
def spectral (h : A.PosSemidef) : Resolution A where
  U := h.isHermitian.eigenvectorUnitary
  val := h.isHermitian.eigenvalues
  nonneg := h.eigenvalues_nonneg
  left := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  right := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  factor := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      h.isHermitian.spectral_theorem

/-- Lift a resolution over an idle tensor factor. -/
def lift (κ : Type*) [DecidableEq κ] [Fintype κ] (D : Resolution A) :
    Resolution ((1 : Matrix κ κ ℝ) ⊗ₖ A) where
  U := (1 : Matrix κ κ ℝ) ⊗ₖ D.U
  val i := D.val i.2
  nonneg i := D.nonneg i.2
  left := by
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      D.left, Matrix.one_mul, one_kronecker_one]
  right := by
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      D.right, Matrix.one_mul, one_kronecker_one]
  factor := by
    have hd : diagonal (fun i : κ × ι => D.val i.2) =
        (1 : Matrix κ κ ℝ) ⊗ₖ diagonal D.val := by
      change _ = diagonal (fun _ => (1 : ℝ)) ⊗ₖ diagonal D.val
      simp only [diagonal_kronecker_diagonal, one_mul]
    rw [hd, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, ← D.factor]

theorem diagonalize (D : Resolution A) : D.Uᵀ * A * D.U = diagonal D.val := by
  conv_lhs => arg 1; arg 2; rw [D.factor]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.left, Matrix.one_mul,
    Matrix.mul_assoc, D.left, Matrix.mul_one]

theorem trace_mul (D : Resolution A) (X : Matrix ι ι ℝ) :
    (A * X).trace = ∑ j, D.val j * (D.Uᵀ * X * D.U) j j := by
  calc
    _ = (D.U * (diagonal D.val * (D.Uᵀ * X))).trace := by
      simp only [D.factor, Matrix.mul_assoc]
    _ = _ := by
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc, trace, diag_apply, diagonal_mul]

/-- The overlap matrix has the eigenvectors of `A` as columns written
in the eigenbasis of `S`. -/
def overlap (D : Resolution A) (E : Resolution S) := E.Uᵀ * D.U

def weight (D : Resolution A) (E : Resolution S) (i j : ι) :=
  D.val j * (D.overlap E i j) ^ 2

theorem weight_nonneg (D : Resolution A) (E : Resolution S) (i j : ι) :
    0 ≤ D.weight E i j := mul_nonneg (D.nonneg j) (sq_nonneg _)

theorem sum_column (D : Resolution A) (E : Resolution S) (j : ι) :
    ∑ i, D.weight E i j = D.val j := by
  have hm : (D.overlap E)ᵀ * D.overlap E = 1 := by
    rw [overlap, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc E.U, E.right, Matrix.one_mul, D.left]
  have hh := congrArg (fun X => X j j) hm
  simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, ← sq] at hh
  simp only [weight, ← Finset.mul_sum, hh, mul_one]

theorem sum_row (D : Resolution A) (E : Resolution S) (i : ι) :
    ∑ j, D.weight E i j = (E.Uᵀ * A * E.U) i i := by
  have hm : E.Uᵀ * A * E.U = D.overlap E * diagonal D.val * (D.overlap E)ᵀ := by
    simp only [D.factor, overlap, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hm, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal, transpose_apply, weight]
  ring

variable [Fintype κ] [DecidableEq κ]

theorem sum_group {B : Matrix (ι × κ) (ι × κ) ℝ} (D : Resolution B)
    (E : Resolution (traceLeft B)) (k : κ) :
    ∑ a : ι, ∑ j, D.weight (E.lift ι) (a, k) j = E.val k := by
  simp_rw [sum_row]
  rw [← traceLeft_apply]
  change traceLeft (((1 : Matrix ι ι ℝ) ⊗ₖ E.U)ᵀ * B * ((1 : Matrix ι ι ℝ) ⊗ₖ E.U)) k k = _
  rw [traceLeft_mul_one_kronecker, ← kroneckerMap_transpose, transpose_one,
    traceLeft_one_kronecker_mul, E.diagonalize, diagonal_apply_eq]

theorem weight_le {B : Matrix (ι × κ) (ι × κ) ℝ} (D : Resolution B)
    (E : Resolution (traceLeft B)) (i j : ι × κ) :
    D.weight (E.lift ι) i j ≤ (E.lift ι).val i := by
  calc
    _ ≤ ∑ l, D.weight (E.lift ι) i l :=
      Finset.single_le_sum (fun l _ => D.weight_nonneg _ i l) (Finset.mem_univ j)
    _ ≤ ∑ a : ι, ∑ l, D.weight (E.lift ι) (a, i.2) l :=
      Finset.single_le_sum (fun a _ =>
        Finset.sum_nonneg fun l _ => D.weight_nonneg _ (a, i.2) l) (Finset.mem_univ i.1)
    _ = _ := D.sum_group E i.2

end Resolution

end UniqueCFT.Entropy.SSA
end
