module

public import UniqueCFT.Model.Report.Profile.LevelPower

/-! A common normed coordinate space for each lifted physical level.
The coefficient tensor itself is unchanged. This keeps the inherited
topologies on unmarked tensor products out of the choice of norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (level finite_level)
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ) (d : ℝ)

def Frame (A : Type) [CommRing A] [Algebra ℝ A]
    (_hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ) (d : ℝ) :=
  A ⊗[ℝ] ↥(level hcf.1 d)

namespace Frame

instance : NormedAddCommGroup (Frame A hμ hcf d) := by
  let _ := finite_level hμ hcf.1 d
  exact inducedGroup (A ⊗[ℝ] ↥(level hcf.1 d))

instance : NormedSpace ℝ (Frame A hμ hcf d) := by
  let _ := finite_level hμ hcf.1 d
  exact inducedSpace (A ⊗[ℝ] ↥(level hcf.1 d))

instance : FiniteDimensional ℝ (Frame A hμ hcf d) := by
  let _ := finite_level hμ hcf.1 d
  exact inferInstanceAs (FiniteDimensional ℝ (A ⊗[ℝ] ↥(level hcf.1 d)))

instance : Module A (Frame A hμ hcf d) :=
  inferInstanceAs (Module A (A ⊗[ℝ] ↥(level hcf.1 d)))

instance : IsScalarTower ℝ A (Frame A hμ hcf d) :=
  inferInstanceAs (IsScalarTower ℝ A (A ⊗[ℝ] ↥(level hcf.1 d)))

def coord : Frame A hμ hcf d ≃ₗ[ℝ] A ⊗[ℝ] ↥(level hcf.1 d) :=
  LinearEquiv.refl ℝ (A ⊗[ℝ] ↥(level hcf.1 d))

def coordA : Frame A hμ hcf d ≃ₗ[A] A ⊗[ℝ] ↥(level hcf.1 d) :=
  LinearEquiv.refl A (A ⊗[ℝ] ↥(level hcf.1 d))

theorem coordA_apply (x : Frame A hμ hcf d) :
    coordA A hμ hcf d x = coord A hμ hcf d x := rfl

end Frame
end UniqueCFT.Report.Profile
end
