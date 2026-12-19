module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Definition
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The Jacobian of a Euclidean conformal generator in the coordinate basis. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

theorem dilation_smooth (g : Generator) : ContDiff ℝ ∞ (dilation g) := by
  unfold dilation dotProduct
  fun_prop

theorem velocity_smooth (g : Generator) : ContDiff ℝ ∞ (ConformalCharge.velocity g) := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [ConformalCharge.velocity, UniqueCFT.radius_sq_eq_dotProduct, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  fun_prop

theorem rotation_skew (g : Generator) (u : Point 2) :
    (rotation g u).transpose = -rotation g u := by
  simp only [rotation, Matrix.transpose_add, g.hR, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_vecMulVec, neg_add, ← smul_neg, neg_sub]

/-- Exact quadratic expansion along an affine line. The linear term is
the sum of the local dilation and the antisymmetric rotation. -/
theorem velocity_line (g : Generator) (u w : Point 2) (t : ℝ) :
    ConformalCharge.velocity g (u + t • w) =
      ConformalCharge.velocity g u + t • (dilation g u • w + (rotation g u).mulVec w) +
        t ^ 2 • ((2 * (g.c ⬝ᵥ w)) • w - (radius w ^ 2) • g.c) := by
  funext i
  simp only [ConformalCharge.velocity, dilation, rotation, UniqueCFT.radius_sq_eq_dotProduct,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_comm w u, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

theorem derivative_velocity (g : Generator) (u w : Point 2) :
    fderiv ℝ (ConformalCharge.velocity g) u w =
      dilation g u • w + (rotation g u).mulVec w := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa only [one_smul] using (ht.smul_const w).const_add u
  have hd := ((velocity_smooth g).differentiable (by simp) (u + (0 : ℝ) • w)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 hline
  rw [zero_smul, add_zero] at h
  apply h.unique
  simp only [Function.comp_def, velocity_line]
  exact (((ht.smul_const _).const_add _).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const _)).congr_deriv (by norm_num)

theorem partial_velocity (g : Generator) (u : Point 2) (i j : Fin 3) :
    fderiv ℝ (fun x => ConformalCharge.velocity g x j) u (Pi.single i 1) =
      dilation g u * ((Pi.single i 1 : Point 2) j) + rotation g u j i := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j (ConformalCharge.velocity g u)).comp u
    ((velocity_smooth g).differentiable (by simp) u).hasFDerivAt
  rw [show (fun x => ConformalCharge.velocity g x j) =
    (fun x : Point 2 => x j) ∘ ConformalCharge.velocity g from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, derivative_velocity,
    Matrix.mulVec_single_one]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
