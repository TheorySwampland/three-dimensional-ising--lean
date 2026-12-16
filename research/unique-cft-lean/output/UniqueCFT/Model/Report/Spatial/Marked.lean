module

public import UniqueCFT.Model.Report.Null.LevelResidue
public import UniqueCFT.Model.Report.Spatial.ArcFamily
public import UniqueCFT.Model.Report.Spatial.CenterChart
public import UniqueCFT.Lattice.Report.Arc.EntryCriterion

/-! The same physical level family supplies the residue, the
intertwining identity on the entire tangent space and the two-point
form. All three use the lift of the same reduced zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Lift
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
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

def Pairing : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base), coefficient b.residue.toLinearMap z = 0 →
    Arc.taylorValue b z L.germ.drift = 0 →
    ∀ F : L.ArcFamily hμ hcf hL hr b z, F.Pairing

theorem arc_marked (hu : L.Pairing hμ hcf hL hr)
    (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : Arc.taylorValue b z L.germ.drift = 0) :
    Rigidity.MarkedAt b (L.germ.arcPoint b z) (L.chart.restrict L.action)
      (L.planeCenter hμ hcf hL hr) := by
  obtain ⟨F⟩ := L.arc_family hμ hcf hL hr b z hz hf
  obtain ⟨H,h₀,hH⟩ := hu A b z hz hf F
  refine ⟨F.planeRead L.action L.chart,F.scalarStep,H,
    F.plane_residue L.action L.chart,?_,h₀,hH⟩
  exact F.restricted_transfer L.action L.spectral.odd L.chart (L.germ.arcPoint b z)
    rfl L.mem (L.germ.arc_residue b z hz) (L.germ.arc_fixed b z hz L.analytic hf)

end UniqueCFT.Report.Radial.CubeChart
end
