module

public import UniqueCFT.Model.Report.Spatial.ArcStationary
public import UniqueCFT.Lattice.Report.Arc.InsertionDensity

/-! The actual stationary arc carries all scalar and posterior
symmetries needed to exchange centered insertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D Null Spatial Arc
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)
    {Λ : Local A P.menu.A →ₗ[A] A}

theorem arc_symmetricRows (hz : coefficient b.residue.toLinearMap z = 0)
    (h : L.ArcLaw b z Λ) :
    SymmetricRows (L.arcReverse b z) Λ P.menu.flip (L.action.act Cube.negative) := by
  obtain ⟨_,hE,hspin,hcube⟩ := L.arc_admissible b z
  have hv := L.arc_solved b z hz
  unfold ArcLaw at h
  refine ⟨P.menu.involutive,Cube.negative_involutive L.action.act,L.action.flip _,
    h.unit,h.shift,h.invert,h.invariant,?_,?_⟩
  · rw [←Relabel.spin_reading P.menu.flip P.menu.involutive]
    exact hv.relabel hE hspin (report_spin b D _ L.spectral.odd)
  rw [←Cube.action.relabel_inversion L.action.act Cube.negative Cube.motion_negative]
  exact hv.relabel hE (hcube Cube.negative)
    (report_spatial b D _ L.spectral.odd L.action Cube.negative)

end UniqueCFT.Report.Radial.CubeChart
end
