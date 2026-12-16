module

public import UniqueCFT.Conformal.Spectrum.CenterGeometry
public import UniqueCFT.Conformal.Spectrum.Record
public import UniqueCFT.Conformal.Spectrum.SwapAction
public import UniqueCFT.Conformal.Diamond.CompletedRegion
public import UniqueCFT.Conformal.Domain.PlanarNet
public import UniqueCFT.Lattice.Planar.Dual

/-! Centered diamonds and the actual time-zero readings. A centered
round window is unchanged by the interchange of the spatial axes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Metric Set Entropy.Planar UniqueCFT.Modular.Bisognano
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)

theorem planeSwap_ball (r : ℝ) :
    planeSwap ⁻¹' ball (0 : ℂ) r = ball (0 : ℂ) r :=
  planeSwap_isometry.preimage_ball 0 r

theorem represented_dual :
    Completion.DiskDual (represent (orientedPlane hμ hR) ∘ D.openNet) :=
  Completion.diskDual D _ (fun u _ hA => D.dual (ν := ν) hμ u hA)

theorem center_disk (hp : Completion.PlaneLocal (ground hμ hR).net
    (represent (orientedPlane hμ hR) ∘ D.openNet)) (r : ℝ) :
    Diamond.Future.completed hμ hR (-r) (2*r) = planeReading hμ hR D (ball 0 r) := by
  have he := hp.disk (Completion.generated D _ (ν := ν) hμ)
    (completedGround hμ hR).locality (represented_dual hμ hR D) 0 r
  rw [Function.comp_apply,← orientedPlane_net,planeSwap_ball,D.openNet_eq isOpen_ball] at he
  rw [Diamond.Future.completed,Diamond.Future.completedRegion,Completion.center]
  exact he

end UniqueCFT.GNS.Spectrum.Wick
end
