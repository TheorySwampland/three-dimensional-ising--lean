module

public import UniqueCFT.Model.Report.LinearCenter
public import UniqueCFT.Model.Report.Spatial.Marked
public import UniqueCFT.Analysis.Rigidity.Approx.Artin

/-! Finite symmetric markings imply a genuine relative form for the
cubic chart. The residual equations are tested in the finite basis
of the chart itself and realized using analytic approximation. -/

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

open Null
open scoped TensorProduct

theorem relative_of_arc_marked
    (hm : ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      (b : Base A) (z : A ⊗[ℝ] L.germ.Base), coefficient b.residue.toLinearMap z = 0 →
      Arc.taylorValue b z L.germ.drift = 0 →
      Rigidity.MarkedAt b (L.germ.arcPoint b z) (L.chart.restrict L.action)
        (L.planeCenter hμ hcf hL hr)) :
    ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
      Rigidity.Relative B L.germ.drift := by
  have : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  let d := Module.finBasis ℝ L.germ.Base
  exact L.germ.relative_of_arc_marked d (L.planeCenter hμ hcf hL hr)
    (Rigidity.Approx.artin _) L.analytic (L.planeCenter_injective hμ hcf hL hr) hm

variable [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem relative_of_pairing (hu : L.Pairing hμ hcf hL hr) :
    ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
      Rigidity.Relative B L.germ.drift :=
  L.relative_of_arc_marked hμ hcf hL hr (L.arc_marked hμ hcf hL hr hu)

end UniqueCFT.Report.Radial.CubeChart
end
