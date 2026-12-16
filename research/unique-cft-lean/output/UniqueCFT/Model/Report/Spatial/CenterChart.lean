module

public import UniqueCFT.Model.Report.Spatial.Center

/-! The real level-three projection on the entire invariant plane
restricts to the physical central readout on neutral directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open scoped Classical RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)

def planeCenter : ↥(L.chart.plane L.action) →L[ℝ] ↥(scalarLevel hμ hcf) :=
  (Projection.center hμ hcf hL hr w a).comp (L.chart.includePlane L.action)

theorem planeCenter_apply (v : ↥(L.chart.plane L.action)) :
    L.planeCenter hμ hcf hL hr v = Projection.center hμ hcf hL hr w a (L.chart.J v) := rfl

theorem planeCenter_base :
    (L.planeCenter hμ hcf hL hr).comp L.germ.Base.subtypeL = L.center hμ hcf hL hr := rfl

end UniqueCFT.Report.Radial.CubeChart
end
