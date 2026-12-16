module

public import UniqueCFT.Model.Report.Spatial.ArcFamily
public import UniqueCFT.Model.Report.Spatial.ArcTransport
public import UniqueCFT.Model.Report.Null.FamilyLower

/-! Simultaneous reduction of an entire physical family along a
differential. The lower homogeneous coordinates and the moving
representatives use the same choice of markers at every level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null Spatial Lift MeasureTheory
open _root_.UniqueCFT.Radial (level)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {U : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g U} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)
    {A B : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (b : Base A) (c : Base B) (δ : Arc.Differential A B) (z : A ⊗[ℝ] L.germ.Base)

theorem arc_lower_family (hz : coefficient b.residue.toLinearMap z = 0)
    (F : L.ArcFamily hμ hcf hL hr b z) :
    ∃ G : L.ArcFamily hμ hcf hL hr c (δ.project.toLinearMap.rTensor _ z),
      (∀ e, δ.lowerMap (H := ↥(level hcf.1 e)) (E := ↥(Null.localized P.menu.A)) (F.marker e).M = (G.marker e).M) ∧
      (∀ e, δ.lowerMap (H := ↥(level hcf.1 e)) (E := ↥(level hcf.1 e)) (F.marker e).C = (G.marker e).C) ∧
      ∀ e, δ.lowerMap (H := ↥(Null.localized P.menu.A)) (E := ↥(level hcf.1 e)) (F.marker e).L = (G.marker e).L := by
  have hc := (L.arc_admissible b z).2.1.compatible
  have hv := L.arc_solved b z hz
  unfold ArcFamily arcReading
  rw [← L.arcInput_project b c δ.project z hz]
  exact ⟨F.lower δ c hc hv,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end UniqueCFT.Report.Radial.CubeChart
end
