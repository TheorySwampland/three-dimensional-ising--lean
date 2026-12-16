module

public import UniqueCFT.Model.Report.Spatial.ArcInput
public import UniqueCFT.Lattice.Report.Arc.TaylorTransport
public import UniqueCFT.Lattice.Report.Arc.ReportDot

/-! Reduction of the coefficient algebra and differentiation along
an arc commute with the embedded physical log-ratio chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D Null Spatial
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (δ : Arc.Differential A B)
    (z : A ⊗[ℝ] L.germ.Base) (hz : coefficient b.residue.toLinearMap z = 0)

def arcLift : L.germ.Base → Space P.menu.A := L.chart.includePlane L.action ∘ L.germ.lift

theorem arcLift_analytic : AnalyticAt ℝ L.arcLift 0 :=
  ((L.chart.includePlane L.action).analyticAt _).comp (L.germ.analytic_lift L.analytic)

include hz

theorem arcInput_taylor : L.arcInput b z = Arc.taylorValue b z L.arcLift := by
  have ha : AnalyticAt ℝ L.germ.lift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ L.germ.analytic_lift L.analytic
  rw [arcLift,Arc.taylorValue_linear b z ha]
  exact L.chart.embed_plane L.action (L.germ.arcPoint b z)

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
theorem projected_origin :
    coefficient c.residue.toLinearMap (π.toLinearMap.rTensor _ z) = 0 :=
  (Arc.Jet.project_origin b z c π).trans hz

theorem projected_drift (hf : Arc.taylorValue b z L.germ.drift = 0) :
    Arc.taylorValue c (π.toLinearMap.rTensor _ z) L.germ.drift = 0 := by
  let : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  let : CompleteSpace L.germ.Base := FiniteDimensional.completeSpace ℝ _
  have ha : AnalyticAt ℝ L.germ.drift (coefficient b.residue.toLinearMap z) :=
    hz.symm ▸ L.germ.analytic_drift L.analytic
  rw [←Arc.taylorValue_project b c π z ha,hf,map_zero]

theorem arcInput_project :
    π.toLinearMap.rTensor _ (L.arcInput b z) =
      L.arcInput c (π.toLinearMap.rTensor _ z) := by
  rw [L.arcInput_taylor b z hz,L.arcInput_taylor c _ (L.projected_origin b c π z hz)]
  exact Arc.taylorValue_project b c π z (hz.symm ▸ L.arcLift_analytic)

theorem arcInput_dot :
    δ.dot.rTensor _ (L.arcInput b z) =
      Arc.taylorTangent c (δ.project.toLinearMap.rTensor _ z) L.arcLift (δ.dot.rTensor _ z) := by
  rw [L.arcInput_taylor b z hz]
  exact Arc.taylorValue_dot b c δ z (hz.symm ▸ L.arcLift_analytic)

theorem arcReading_project :
    (L.arcReading b z).project c π = L.arcReading c (π.toLinearMap.rTensor _ z) := by
  rw [arcReading,arcReading,Arc.report_project_eq,L.arcInput_project b c π z hz]

end UniqueCFT.Report.Radial.CubeChart
end
