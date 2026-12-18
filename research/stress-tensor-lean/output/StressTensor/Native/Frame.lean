module

public import StressTensor.Native.Data
public import StressTensor.Shear.Fusion.Basic
import Mathlib.Tactic.FinCases

/-! Extract the double-reflection sector before invoking any detection
argument. This applies also when every response vanishes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}
open Matrix Shear
open StressTensor.Primary (shear transform_shear)
open StressTensor.Primary.Frame (plus minus shear_eq)

def face : Tensor := Matrix.single 0 1 1

def axial : Tensor := Matrix.single 0 0 1 - Matrix.single 1 1 1

theorem face_eq : face = vecMulVec (axis 0) (axis 1) := by
  rw [face, Matrix.single_eq_single_vecMulVec_single]
  rfl

theorem axial_eq : axial = shear (axis 0) (axis 1) := by
  rw [axial, Matrix.single_eq_single_vecMulVec_single,
    Matrix.single_eq_single_vecMulVec_single]
  rfl

theorem face_transform (y : Point 2) : transform (householder y) face =
    vecMulVec ((mirror y).motion (axis 0)) ((mirror y).motion (axis 1)) := by
  rw [face_eq, transform, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    mirror_motion, mirror_motion]

theorem axis_transform (i : Fin 3) :
    transform (householder (axis i)) face = if i = 2 then face else -face := by
  rw [face_transform, face_eq]
  ext j k
  rw [vecMulVec_apply, mirror_axis, mirror_axis]
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 1
    · subst k
      fin_cases i <;> norm_num [vecMulVec_apply]
    simp [vecMulVec_apply, axis_other (Ne.symm hk), apply_ite (fun M : Tensor => M 0 k)]
  simp [vecMulVec_apply, axis_other (Ne.symm hj), apply_ite (fun M : Tensor => M j k)]

theorem face_swap :
    transform (householder (axis 1 - axis 0)) face = face.transpose := by
  have h : (mirror (axis 1 - axis 0)).motion (axis 1) = axis 0 :=
    mirror_compare (by rw [axis_sqLength,axis_sqLength])
  have h' := mirror_twice (axis 1 - axis 0) (axis 1)
  rw [h] at h'
  rw [face_transform, h, h', face_eq, transpose_vecMulVec]

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    (P : Response hμ hs)

theorem W_sector : Sector hμ (P.W face) := by
  refine ⟨P.W_even face, ?_, ?_, ?_, ?_⟩
  · rw [← P.W_mirror, axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← P.W_mirror, axis_transform, ite_eq_right (by decide), map_neg]
  · rw [← P.W_mirror, axis_transform, ite_eq_left rfl]
  · rw [← P.W_mirror, face_swap, P.W_symmetric]

theorem W_pair : P.W (shear plus minus) = (2:ℝ) • P.W face := by
  rw [shear_eq, map_add, ← transpose_single 0 1 (1:ℝ), P.W_symmetric, two_smul]
  rfl

theorem W_axial : P.W axial = (2:ℝ) • reflect hμ tilt (P.W face) := by
  have h : transform (householder tilt) axial = shear plus minus := by
    rw [axial_eq, transform_shear, ← mirror_motion, ← mirror_motion, tilt_first, tilt_second]
    rfl
  apply (reflect hμ tilt).injective
  rw [← P.W_mirror, h, P.W_pair, map_smul, reflect_twice]

variable (hcf : IsConformalField μ Δ) (Q : Response hμ hcf.1)

theorem direction (hn : Q.W face ≠ 0) : Direction hμ hcf.1 (Q.W face) :=
  ⟨Q.W_sector, Q.W_mode hcf face, hn⟩

theorem stressFrame (V : Point 2 → ℝ → Ambient μ) (hn : Q.W face ≠ 0) :
    Fusion.StressFrame hμ hcf.1 (Q.data V) Q.W := by
  refine ⟨?_, Q.W_mirror, fun _ _ _ _ => rfl⟩
  change Direction _ _ (Q.W (shear plus minus))
  rw [Q.W_pair]
  exact ⟨Q.W_sector.smul 2, mode_smul (Q.W_mode hcf face) 2, smul_ne_zero two_ne_zero hn⟩

end Response
end StressTensor.Native
end
