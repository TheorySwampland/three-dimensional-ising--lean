module

public import UniqueCFT.Model.Report.Spatial.ArcAscent
public import UniqueCFT.Model.Report.Spatial.ArcInduction

/-! Ward balance on the physical chart. The posterior fixes a common
mean on every quotient, and the real-jet induction applies to each
specialization of the original marked two-point form. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open scoped Classical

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

theorem arc_balance (hu : L.state.PosteriorUnique) : L.ArcBalance hμ hcf hL hr :=
  L.balance_of_ascent hμ hcf hL hr hu
    (L.ward_ascent_of_rise hμ hcf hL hr (L.rise hμ hcf hL hr hu))

end UniqueCFT.Report.Radial.CubeChart
end
