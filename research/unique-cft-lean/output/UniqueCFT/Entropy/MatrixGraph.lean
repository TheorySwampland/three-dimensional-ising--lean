module

public import UniqueCFT.Entropy.MatrixUniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Uniform graph estimate for the first rational cutoff.
Controlling an unbounded candidate and its transpose on two prepared
test vectors suffices. The size of the original matrix does not occur
in the resulting estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter TopologicalSpace MatrixCutoff
open scoped Topology Matrix Matrix.Norms.L2Operator

variable {H U : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : ∀ n, MatrixRepresentation (U n) (H n)} {J : ∀ n, E →L[ℝ] H n}
    {X : ∀ n, Matrix (U n) (U n) ℝ} {x : E →L[ℝ] E}

namespace MatrixRepresentation

private theorem gram_bound {W : Type*} [Fintype W] [DecidableEq W] (X : Matrix W W ℝ) :
    ‖cut X 0 * Xᵀ‖ ≤ 2 := by
  let Y := cut X 0
  let Z := Y * Xᵀ
  have hs : Zᵀ = Z := by
    simp only [Z, Y, cut, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      denominator, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_pow,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have he : Z * X = X - Y := by
    simpa only [Z, Y, Matrix.mul_assoc, Nat.zero_add, pow_one] using (cut_error X 0).symm
  have ht : Z = X * Yᵀ := by
    rw [← hs]
    exact by simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hh : Z * Z = Z - Y * Yᵀ := by
    calc
      Z * Z = Z * (X * Yᵀ) := congrArg (Z * ·) ht
      _ = Z - Y * Yᵀ := by rw [← Matrix.mul_assoc, he, Matrix.sub_mul, ← ht]
  have hyy : ‖Y * Yᵀ‖ ≤ 1 := by
    have hy : ‖Yᵀ‖ ≤ 1 := by rw [show Y = cut X 0 from rfl, cut_transpose]; exact cut_norm _ _
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (cut_norm X 0)).trans hy)
  have hz := Matrix.l2_opNorm_conjTranspose_mul_self Z
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hs, hh] at hz
  change ‖Z‖ ≤ 2
  nlinarith only [hz, norm_sub_le Z (Y * Yᵀ), hyy, sq_nonneg (‖Z‖ - 2)]

theorem graph_estimate {W F : Type*} [Fintype W] [DecidableEq W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (r : MatrixRepresentation W F) (Y : Matrix W W ℝ) (a b c : F) :
    dist (r.action (cut Y 0) (a + c)) b ≤
      3 * dist (r.action Y a) b + dist (adjoint (r.action Y) b) c := by
  let A := r.action Y
  let Z := r.action (cut Y 0)
  let W' := r.action (cut Y 0 * Yᵀ)
  have hZ : ‖Z‖ ≤ 1 := (r.bound _).trans (cut_norm _ _)
  have hW : ‖W'‖ ≤ 2 := (r.bound _).trans (gram_bound _)
  have hWA (v) : W' v = Z (adjoint A v) := by
    simp only [W', Z, A, r.mul, r.transpose, comp_apply]
  have he : Z a + W' (A a) = A a := by
    have ht := sub_eq_iff_eq_add.mp (cut_error Y 0)
    rw [pow_one, ← Matrix.mul_assoc] at ht
    have hu := congrArg (fun T => r.action T a) ht
    simp only [r.add, r.mul (cut Y 0 * Yᵀ), add_apply, comp_apply] at hu
    exact (add_comm _ _).trans hu.symm
  have hid : Z (a + c) - b =
      A a - b + W' (b - A a) + Z (c - adjoint A b) := by
    rw [map_add, map_sub, map_sub, ← hWA, show Z a = A a - W' (A a) from
      eq_sub_of_add_eq he]
    abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  change ‖Z (a + c) - b‖ ≤ 3 * ‖A a - b‖ + ‖adjoint A b - c‖
  rw [hid]
  have hw := (W'.le_opNorm (b - A a)).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hz := (Z.le_opNorm (c - adjoint A b)).trans (mul_le_of_le_one_left (norm_nonneg _) hZ)
  rw [norm_sub_rev b (A a)] at hw
  rw [norm_sub_rev c (adjoint A b)] at hz
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hz).trans ?_)
  linarith only [hw]

end MatrixRepresentation

end UniqueCFT.Entropy.Kosaki
end
