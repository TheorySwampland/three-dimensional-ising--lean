module

public import UniqueCFT.Model.Report.Spatial.ArcOrder
public import UniqueCFT.Model.Report.Spatial.ArcKernelResidue
public import UniqueCFT.Model.Report.Profile.WardZero

/-! The first stage of the simultaneous Ward induction is the real
primary Ward equation for the full collection of marked positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open _root_.UniqueCFT.Radial (scalarLevel level)
open _root_.UniqueCFT.Rigidity.Arc (RealJet TangentJet)
open scoped Classical TensorProduct RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)

theorem all_ward_zero (hu : L.state.PosteriorUnique) :
    L.AllWard hμ hcf hL hr 0 := by
  intro ι _ _ _ z hz _ F ℓ hℓ
  have h₀ := L.arc_kernel_residue hμ hcf hL hr hu (RealJet.base 0) z hz F hℓ (ι := ι)
  refine Profile.ward_zero hμ hcf (RealJet.base 0) _ F.scalarStep _
    RealJet.zero_order F.scalarStep_nilpotent h₀ ?_
  intro _ _ _ _ y hy
  exact L.arc_joint hμ hcf hL hr (RealJet.base 0) z hz F hℓ y hy

end UniqueCFT.Report.Radial.CubeChart
end
