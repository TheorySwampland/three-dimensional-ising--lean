module

public import UniqueCFT.Model.Report.Spatial.ArcInput
public import UniqueCFT.Model.Report.Null.JetLevel

/-! The entire radial family associated with one zero of the
center equation, for the same physical realization and alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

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
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)

abbrev ArcFamily := LevelFamily hμ hcf L.state.fixed L.state.sound L.state.eligible
  L.state.stationary hL hr C.ratio b (L.arcInput b z) (L.arcReading b z)

theorem arc_family (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : Arc.taylorValue b z L.germ.drift = 0) :
    Nonempty (L.ArcFamily hμ hcf hL hr b z) :=
  level_family hμ hcf L.state.fixed L.state.sound L.state.eligible L.state.stationary
    hL hr C.ratio (L.arc_code b z hz) (L.arc_admissible b z).2.1 (L.arc_matches b z)
      L.spectral.odd (L.arc_fixed b z hz hf).2.2.center

end UniqueCFT.Report.Radial.CubeChart
end
