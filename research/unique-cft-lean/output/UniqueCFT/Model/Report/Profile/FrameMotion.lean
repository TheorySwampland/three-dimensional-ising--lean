module

public import UniqueCFT.Model.Report.Profile.Frame
public import UniqueCFT.Model.Report.Null.RadialCut

/-! The finite coordinates of an entire energy level carry the
generating symmetries of its scalar part. Their joint fixed subspace
contains the full annulus integral of an equivariant kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Frame

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null
open _root_.UniqueCFT.Radial (level axis mirror)
open Rigidity.Profile (radialCut radialCut_cutoff)
open Rigidity.Ward (annulus)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}

def normal : Generator → Point 2
  | .parity => 0
  | .single i => axis i
  | .exchange i j _ => axis j - axis i

def motion (g : Generator) : Frame A hμ hcf d →L[ℝ] Frame A hμ hcf d :=
  let T := (coord A hμ hcf d).symm.toLinearMap.comp
    (((levelAction hμ hcf d g).baseChange A).restrictScalars ℝ |>.comp
      (coord A hμ hcf d).toLinearMap)
  LinearMap.toContinuousLinearMap T

theorem coord_motion (g : Generator) (x : Frame A hμ hcf d) :
    coord A hμ hcf d (motion g x) =
      (levelAction hμ hcf d g).baseChange A (coord A hμ hcf d x) := rfl

theorem annulus_fixed (f : Point 2 → Frame A hμ hcf d) (hf : ContinuousOn f {z | z ≠ 0})
    (hs : ∀ g z, z ≠ 0 → motion g (f z) = f ((mirror (normal g)).motion z)) (t : ℝ) :
    levelInclude hμ hcf A d (levelProject hμ hcf A d
      (coord A hμ hcf d (annulus radialCut f t))) = coord A hμ hcf d (annulus radialCut f t) := by
  have hu (g : Generator) :
      (levelAction hμ hcf d g).baseChange A (coord A hμ hcf d (annulus radialCut f t)) =
        coord A hμ hcf d (annulus radialCut f t) := by
    rw [← coord_motion]
    exact congrArg (coord A hμ hcf d)
      (annulus_action radialCut_cutoff hf (normal g) (motion g).toLinearMap
        (radialCut_mirror (normal g)) (hs g) t)
  exact levelInclude_fixed hμ hcf A _ (hu .parity) (fun i => hu (.single i))
    (fun i j h => hu (.exchange i j h))

end UniqueCFT.Report.Profile.Frame
end
