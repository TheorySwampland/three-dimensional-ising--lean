module

public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Conformal.ObservationBoundJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant

/-! The Jacobian of inversion on a configuration of insertions.
A fixed reflection and two translations reduce the differentiation
to the regular special conformal chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Observation
open Set Filter
open scoped Topology

def axis : Point 2 := ![1,0,0]

private theorem axis_unit : sqLength axis = 1 := by
  norm_num [sqLength,dotProduct,axis,Fin.sum_univ_succ]

def normal : Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap (axisReflection axis).toLin'

private theorem normal_twice (x : Point 2) : normal (normal x) = x := by
  have h := axisReflection_orthogonal axis_unit
  have ht : (axisReflection axis).transpose = axisReflection axis := by
    simp only [axisReflection, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  rw [ht] at h
  change (axisReflection axis).mulVec ((axisReflection axis).mulVec x) = x
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

private theorem normal_abs_det : |normal.det| = 1 := by
  change |LinearMap.det (axisReflection axis).toLin'| = 1
  rw [LinearMap.det_toLin']
  have h := congrArg Matrix.det (axisReflection_orthogonal axis_unit)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp h with he | he <;> simp [he]

def derivative (x : Point 2) : Point 2 →L[ℝ] Point 2 :=
  normal.comp (specialDifferential axis (x+axis))

variable {x : Point 2}

private theorem regular (hx : x ≠ 0) : 0 < specialDenom axis (x+axis) := by
  rw [specialDenom_translate_one axis_unit]
  exact sqLength_pos hx

theorem hasFDerivAt_inv (hx : x ≠ 0) : HasFDerivAt inv (derivative x) x := by
  have hh := ((hasFDerivAt_specialMap (regular hx)).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const axis)).add_const axis
  have h := normal.hasFDerivAt.comp x hh
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp only [Function.comp_apply,id_eq,specialMap_translate axis_unit hy,
    neg_add_cancel_right]
  exact (normal_twice (inv y)).symm

theorem abs_det (hx : x ≠ 0) : |(derivative x).det| = (radius x ^ 2)⁻¹ ^ 3 := by
  have he : (derivative x).det = normal.det * (specialDifferential axis (x+axis)).det :=
    LinearMap.det_comp normal.toLinearMap (specialDifferential axis (x+axis)).toLinearMap
  rw [he,abs_mul,normal_abs_det,one_mul,abs_det_specialDifferential (regular hx),
    specialDenom_translate_one axis_unit,radius_sq]

def positions {n : ℕ} (x : Config 2 n) : Config 2 n := fun i => inv (x i)

def differential {n : ℕ} (x : Config 2 n) : Config 2 n →L[ℝ] Config 2 n :=
  ContinuousLinearMap.piMap (fun i => derivative (x i))

variable {n : ℕ} {z : Config 2 n}

theorem positions_twice (y : Config 2 n) : positions (positions y) = y :=
  funext fun i => inv_inv (y i)

theorem hasFDerivAt_positions (hz : ∀ i, z i ≠ 0) :
    HasFDerivAt positions (differential z) z :=
  hasFDerivAt_pi.mpr fun i =>
    (hasFDerivAt_inv (hz i)).comp z (f := fun y : Config 2 n => y i)
      (hasFDerivAt_apply i z)

theorem abs_det_positions (hz : ∀ i, z i ≠ 0) :
    |(differential z).det| = ∏ i, (radius (z i) ^ 2)⁻¹ ^ 3 := by
  have he : (differential z).det = ∏ i, (derivative (z i)).det :=
    LinearMap.det_pi (fun i => (derivative (z i)).toLinearMap)
  rw [he,Finset.abs_prod]
  exact Finset.prod_congr rfl (fun i _ => abs_det (hz i))

end UniqueCFT.Kelvin
end
