module

public import UniqueCFT.Model.LocalTest
public import UniqueCFT.Conformal.Pressure.Budget.Rectangle

/-! Each fixed opening needs its own vanishing sequence of costs.
This permits the same comparison on a bounded secant trajectory even
in the absence of a bound on the infinitesimal contact slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Entropy Entropy.Planar Entropy.Pulse Entropy.Pressure.Budget Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh : ℕ → ℝ} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)
    (D : CutData (completedKinematics hμ hR).system)
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net))

include D ht

theorem completed_remote_of_range : RemoteUpper (completedGround hμ hR) := by
  let D₀ := canonical (ν := ν) hμ
  intro w g f hg hf
  exact upper_rectangle_of_range (completedKinematics hμ hR) D (vacuum_information R)
    (completed_local hμ hR) ht (completed_horizontal hμ hR) (completed_rigid hμ hR)
    (D₀.propagates (ν := ν) hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR D₀)
      (completed_covariant hμ hR))
    (fun ho σ hs => completed_slice_tests hμ hR ho σ hs) hg hf

theorem completed_comparison_of_range (a : ℝ) :
    Pressure.Budget.Comparison (completedGround hμ hR) a := by
  apply Comparison.of_remote D
  exact fun hg hf => completed_remote_of_range hμ hR D ht hg hf

theorem completed_local_test_of_range
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net)) (a : ℝ) :
    LocalTest (completedGround hμ hR) a := by
  intro L ρ s b i q
  exact RemoteUpper.localTest (completed_remote_of_range hμ hR D ht) D
    (vacuum_information R) (completed_local hμ hR) (completed_horizontal hμ hR) hc q

end UniqueCFT.GNS
end
