module

public import UniqueCFT.Model.Report.Spatial.Transport
public import UniqueCFT.Model.Report.Split
public import UniqueCFT.Lattice.Report.Spatial.Fixed
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Null.RelabelMass

/-! Symmetry of the physical radial code follows from invariance of
the selected single-cell kernel and the continuum field. This uses
oddness of the blocking ratio at the kernel selection step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open MeasureTheory QFTModel.Ising3D Selection Lift _root_.UniqueCFT.Report.Radial
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {D₀ : Action G}
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {V : Set LawProfile} {x : LawProfile} {t : Gain P}
    {C : Chart P n w a D.slot t V}

theorem MenuAction.code_symmetric (q : MenuAction D₀ P.menu) (R : Physical D C x)
    (hs : R.Spectral) (g : G) : (D₀.relabel q.act g).Symmetric w R.code := by
  have he := (R.sound.realized R.eligible).encoded_spec w a
  apply (D₀.relabel q.act g).symmetric_of_mass he
  intro y j
  obtain ⟨s,hs'⟩ := R.sound.sample
  have hi := (q.symmetric g).fixed hs.odd R.sound R.eligible R.stationary
  have hp := (D₀.motion g).rigid.preserving hs'.field
  rw [D₀.relabel_table,Projection.mass,Projection.mass,
    ← hp.integral_comp' (Lift.record R.K (box j) (D₀.transport q.act g y))]
  exact integral_congr_ae (D₀.record_motion hs'.field q.act g hi y j)

end UniqueCFT.Report.Spatial
end
