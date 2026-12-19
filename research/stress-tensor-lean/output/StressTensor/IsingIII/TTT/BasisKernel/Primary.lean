module

public import StressTensor.IsingIII.TTT.BasisKernel.Edge
import StressTensor.IsingIII.TTT.BasisKernel.Algebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A change of orthogonal frames at the vertices acts on the three
transported tests by the same frame at the last vertex. This gives both
primary laws for the explicit three-stress kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.ThreePoint (similarity_radius)

variable (p q : ℝ) {u x y : Point 2}

private theorem value_transport (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B C : Tensor) {u' x' y' : Point 2} {U X Y : Tensor} {c : ℝ}
    (hY : Y.transpose * Y = 1)
    (h₁ : inversionMatrix (u' - y') * U = Y * inversionMatrix (u - y))
    (h₂ : inversionMatrix (x' - y') * X = Y * inversionMatrix (x - y))
    (h₃ : inversionMatrix (u' - x') * U = X * inversionMatrix (u - x))
    (h₄ : inversionMatrix (y' - u') * Y = U * inversionMatrix (y - u))
    (hw : weight u x y = c * weight u' x' y') :
    value p q u' x' y' (transform U A) (transform X B) (transform Y C) =
      c * value p q u x y A B C := by
  rw [edge_rev u' x', edge_rev u x] at h₃
  rw [edge_rev y' u', edge_rev y u] at h₄
  have hl : loop u' x' y' * Y = Y * loop u x y := by
    rw [loop, Matrix.mul_assoc, h₄, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ U, h₃,
      ← Matrix.mul_assoc, h₂, loop]
    simp only [Matrix.mul_assoc]
  have hr : loop u' x' y' = transform Y (loop u x y) := by
    rw [transform, ← hl, Matrix.mul_assoc, mul_eq_one_symm hY, Matrix.mul_one]
  have hn := (weight_pos hux huy hxy).ne'
  have hn' : weight u' x' y' ≠ 0 := right_ne_zero_of_mul (hw ▸ hn)
  rw [value, value, transform_comp, transform_comp, transform_comp, h₁, h₂, hl, hr,
    ← transform_comp, ← transform_comp, ← transform_comp, shape_equiv p q hY,
    ← mul_div_assoc, div_eq_div_iff hn' hn, hw]
  ring

private theorem edge_similarity {Q : Tensor} (hQ : Q.transpose * Q = 1) {r : ℝ} (hr : 0 < r)
    (v a b : Point 2) :
    inversionMatrix (r • Q.mulVec a + v - (r • Q.mulVec b + v)) * Q =
      Q * inversionMatrix (a - b) := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← mulVec_sub, reflection_scale hr.ne',
    reflection_rotate hQ]

/-- Orthogonal similarities include spatial reflections. -/
theorem value_similarity (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A B C : Tensor)
    {Q : Tensor} (hQ : Q.transpose * Q = 1) {r : ℝ} (hr : 0 < r) (v : Point 2) :
    value p q (r • Q.mulVec u + v) (r • Q.mulVec x + v) (r • Q.mulVec y + v)
      (transform Q A) (transform Q B) (transform Q C) =
      r ^ (-(9 : ℝ)) * value p q u x y A B C := by
  refine value_transport p q hux huy hxy A B C hQ (edge_similarity hQ hr v u y)
    (edge_similarity hQ hr v x y) (edge_similarity hQ hr v u x)
    (edge_similarity hQ hr v y u) ?_
  rw [weight, weight, similarity_radius hr hQ, similarity_radius hr hQ,
    similarity_radius hr hQ, Real.rpow_neg hr.le]
  norm_num
  field_simp

private theorem edge_inversion {a b : Point 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    inversionMatrix (Kelvin.inv a - Kelvin.inv b) * inversionMatrix a =
      inversionMatrix b * inversionMatrix (a - b) := by
  rw [edge_rev (Kelvin.inv a) (Kelvin.inv b), edge_inv hb ha hab.symm,
    Matrix.mul_assoc, reflection_sq ha, Matrix.mul_one, edge_rev b a]

/-- Every endpoint contributes its own reflection and sixth power of
the radius under Kelvin inversion. -/
theorem value_inversion (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (A B C : Tensor)
    (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    value p q (Kelvin.inv u) (Kelvin.inv x) (Kelvin.inv y)
      (transform (inversionMatrix u) A) (transform (inversionMatrix x) B)
      (transform (inversionMatrix y) C) =
      radius u ^ 6 * radius x ^ 6 * radius y ^ 6 * value p q u x y A B C := by
  refine value_transport p q hux huy hxy A B C (reflection_orthogonal hy)
    (edge_inversion hu hy huy) (edge_inversion hx hy hxy) (edge_inversion hu hx hux)
    (edge_inversion hy hu huy.symm) ?_
  rw [weight, weight, Kelvin.inv, Kelvin.inv, Kelvin.inv, radius_sub_inversion hu hx,
    radius_sub_inversion hu hy, radius_sub_inversion hx hy]
  have hu' := radius_pos_of_ne _ hu
  have hx' := radius_pos_of_ne _ hx
  have hy' := radius_pos_of_ne _ hy
  field_simp

end StressTensor.IsingIII.TTT.BasisKernel
end
