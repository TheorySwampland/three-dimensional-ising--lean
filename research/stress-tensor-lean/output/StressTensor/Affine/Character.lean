module

public import StressTensor.Affine.Cube
public import StressTensor.Mirror.Character

/-! The centered affine scores and the proposed one-ring templates
lie in the same two signed cubic sectors at every finite width. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Mirror (Frame Character)
open StressTensor.Measurement (shear symmetricProbe)
open StressTensor.Unit (Channel)

variable (ν : CriticalState) {s : ℕ} (hs : Odd s) (M : ℝ)

def frame : Channel → Frame
  | .bond => .tilted
  | .face => .axis

theorem polarization_cube (j : Channel) :
    rotate (frame j).first j.polarization = -j.polarization ∧
    rotate (frame j).second j.polarization = -j.polarization ∧
    rotate (Cube.axisReflection 2) j.polarization = j.polarization ∧
    rotate (frame j).swap j.polarization = j.polarization := by
  cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [rotate, frame, Frame.first, Frame.second, Frame.swap, Cube.exchange,
      Cube.axisReflection, Cube.sign, Channel.polarization, shear, symmetricProbe,
      Matrix.single_apply, Equiv.swap_apply_def]

theorem fixed_neg (s : ℕ) (A : Tensor) : fixed ν s M (-A) = -fixed ν s M A := by
  simpa only [neg_one_smul] using fixed_smul ν s M A (-1)

include hs in
theorem fixed_character (j : Channel) : Character (frame j) (fixed ν s M j.polarization) where
  even := fixed_even _ _ _ _
  first σ := by rw [fixed_cube _ _ ν M hs, (polarization_cube j).1, fixed_neg, Pi.neg_apply]
  second σ := by rw [fixed_cube _ _ ν M hs, (polarization_cube j).2.1, fixed_neg, Pi.neg_apply]
  third σ := by rw [fixed_cube _ _ ν M hs, (polarization_cube j).2.2.1]
  swap σ := by rw [fixed_cube _ _ ν M hs, (polarization_cube j).2.2.2]

theorem profile_character (l ω : ℝ) (j : Channel) (R : ℝ) :
    Character (frame j) ((profile ν l ω j.polarization).value R) :=
  fixed_character ν (side_odd l R) (cutoff l ω R) j

end StressTensor.Affine
end
