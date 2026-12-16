module

public import UniqueCFT.Model.StageRows
public import UniqueCFT.Model.PlaneSplit
public import UniqueCFT.Model.ThinAffine
public import UniqueCFT.Conformal.Pressure.Variation.Narrow
public import UniqueCFT.Conformal.Pressure.Variation.Pairing

/-! Physical replacement of any pair of marked words with equal
terminal frames. Both the affine prices and the exact boxed
decompositions are obtained on the given reconstructed plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Entropy Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Pulse.Variation Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh : ℕ → ℝ} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

theorem completed_stage_rows
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net)) (r : ℝ) :
    StageRows (completedKinematics hμ hR) (vacuum_information R) r := by
  refine stage_rows_of_narrow hμ hR hc ht ?_
  dsimp only
  intro w τ k s V c D d _ _ _ hcap _ _ hs
  let G := completedGround hμ hR
  let C := completed_cuts hμ hR hc
  let v := vacuum_information R
  have ha : AffinePrices G := completed_affine hμ hR C hc ht
  have hh := completed_horizontal hμ hR
  have hr := completed_rigid hμ hR
  have hp := physical_propagation hμ hR
  have hpair : Paired G.net G.vacuum s :=
    paired C v (completed_thin_plane hμ hR ht) hc ha hh hr hp
      (fun ho σ hσ => completed_slice_tests hμ hR ho σ hσ)
      (completed_local_split hμ hR) (completed_thick_dual hμ hR) hcap d D hs
  intro l p q r l' r' he hw hw'
  exact narrow_of_paired C d D v hs ha hh hr hp hpair he hw hw'

end UniqueCFT.GNS
end
