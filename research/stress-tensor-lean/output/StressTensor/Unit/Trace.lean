module

public import StressTensor.Native.Frame
public import StressTensor.TwoPoint.Geometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The affine response may contain a scalar trace. Project it away
before matching the lattice data, whose trace is identically zero. This
leaves both measured shear channels unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Matrix QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def traceFree : Tensor →ₗ[ℝ] Tensor where
  toFun A := A - (A.trace / 3) • (1 : Tensor)
  map_add' A B := by rw [trace_add, add_div, add_smul, add_sub_add_comm]
  map_smul' c A := by
    rw [RingHom.id_apply, trace_smul, smul_eq_mul, mul_div_assoc, smul_sub, smul_smul]

theorem traceFree_one : traceFree 1 = 0 := by
  change (1 : Tensor) - (trace (1 : Tensor) / 3) • (1 : Tensor) = 0
  rw [trace_one, Fintype.card_fin]
  norm_num

theorem traceFree_of_zero {A : Tensor} (h : A.trace = 0) : traceFree A = A := by
  change A - (A.trace / 3) • (1 : Tensor) = A
  rw [h, zero_div, zero_smul, sub_zero]

theorem traceFree_transpose (A : Tensor) : traceFree A.transpose = (traceFree A).transpose := by
  change A.transpose - (A.transpose.trace / 3) • (1 : Tensor) =
    (A - (A.trace / 3) • (1 : Tensor)).transpose
  rw [trace_transpose, transpose_sub, transpose_smul, transpose_one]

theorem traceFree_transform {Q : Tensor} (hQ : Q.transpose * Q = 1) (A : Tensor) :
    traceFree (transform Q A) = transform Q (traceFree A) := by
  change transform Q A - ((transform Q A).trace / 3) • (1 : Tensor) =
    transform Q (A - (A.trace / 3) • (1 : Tensor))
  rw [TwoPoint.transform_trace hQ, transform, transform, mul_sub, sub_mul, mul_smul_comm,
    mul_one, smul_mul_assoc, mul_eq_one_comm.mp hQ]

theorem traceFree_face : traceFree Native.face = Native.face := by
  apply traceFree_of_zero
  norm_num [Native.face, trace, Fin.sum_univ_three, single_apply]

theorem traceFree_axial : traceFree Native.axial = Native.axial := by
  apply traceFree_of_zero
  norm_num [Native.axial, trace, Fin.sum_univ_three, single_apply]

end StressTensor.Unit

namespace StressTensor.Native.Response

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    (P : Response hμ hs)

def traceless : Response hμ hs where
  eval := P.eval.comp traceFree
  localize A G hG := P.localize (traceFree A) G hG
  spinFlip A G := P.spinFlip (traceFree A) G
  mirror y A G := by
    rw [LinearMap.comp_apply, traceFree_transform (householder_orthogonal y)]
    exact P.mirror y (traceFree A) G
  symmetric A G := by
    rw [LinearMap.comp_apply, traceFree_transpose]
    exact P.symmetric (traceFree A) G
  dilate A t ht G := P.dilate (traceFree A) t ht G

theorem W_traceless (A : Tensor) : P.traceless.W A = P.W (traceFree A) := rfl

theorem W_traceless_one : P.traceless.W 1 = 0 := by rw [W_traceless, traceFree_one, map_zero]

theorem W_traceless_face : P.traceless.W face = P.W face := by rw [W_traceless, traceFree_face]

theorem W_traceless_axial : P.traceless.W axial = P.W axial := by rw [W_traceless, traceFree_axial]

end StressTensor.Native.Response
end
