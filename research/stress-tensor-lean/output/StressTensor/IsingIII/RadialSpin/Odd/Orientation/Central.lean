module

public import StressTensor.Primary.Frame.Rotation
import Mathlib.Tactic.FinCases

/-! Spatial inversion commutes with every reflection on the radial
sphere. Composing inversion with the first coordinate reflection
gives the half turn in the complementary plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

private theorem central_vector (w : Point 2) :
    (mirror (axis 0)).motion ((mirror (axis 1)).motion ((mirror (axis 2)).motion w)) =
      (-1 : ℝ) • w := by
  funext k
  rw [mirror_axis, mirror_axis, mirror_axis, neg_one_smul, Pi.neg_apply]
  fin_cases k <;> norm_num

theorem invert_reflect (w : Point 2) (x : Space μ) :
    invert hμ (reflect hμ w x) = reflect hμ w (invert hμ x) := by
  have he (v z : Point 2) (u : Space μ) :
      reflect hμ v (reflect hμ z u) = reflect hμ ((mirror v).motion z) (reflect hμ v u) := by
    rw [← reflect_conjugate, reflect_twice]
  rw [← invert_axis, ← invert_axis, he (axis 2) w, he (axis 1) ((mirror (axis 2)).motion w),
    he (axis 0) ((mirror (axis 1)).motion _), central_vector,
    reflect_normal_smul hμ _ (by norm_num)]

theorem invert_turn (i j : Fin 3) (t : ℝ) (x : Space μ) :
    invert hμ (turn hμ i j t x) = turn hμ i j t (invert hμ x) := by
  rw [turn_apply, turn_apply, invert_reflect, invert_reflect]

private theorem normal_half :
    planeNormal 1 2 (Real.pi/2) = (-1 : ℝ) • axis 1 := by
  simp [planeNormal]

theorem inverted_axis_turn (x : Space μ) :
    invert hμ (reflect hμ (axis 0) x) = turn hμ 1 2 (Real.pi/2) x := by
  rw [invert_reflect, ← invert_axis, reflect_twice, turn_apply, normal_half,
    reflect_normal_smul hμ _ (by norm_num)]

theorem inverted_axis_matrix : Primary.Frame.rotation 1 2 (Real.pi/2) = -householder (axis 0) := by
  have hn : householder ((-1 : ℝ) • axis 1) = householder (axis 1) :=
    congrArg UniqueCFT.Coupling.Rigid.Q (mirror_normal_smul (axis 1) (by norm_num : (-1 : ℝ) ≠ 0))
  rw [Primary.Frame.rotation, normal_half, hn, Matrix.ext_iff_mulVec]
  intro x
  have he := congrArg (mirror (axis 0)).motion (central_vector x)
  rw [mirror_twice, mirror_smul, neg_one_smul] at he
  rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, ← mirror_motion, ← mirror_motion,
    ← mirror_motion]
  exact he

end StressTensor.IsingIII.RadialSpin.Odd
end
