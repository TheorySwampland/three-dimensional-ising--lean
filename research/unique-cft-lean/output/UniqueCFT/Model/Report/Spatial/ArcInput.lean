module

public import UniqueCFT.Model.Report.Spatial.CubeChart
public import UniqueCFT.Model.Report.Spatial.FixedArc
public import UniqueCFT.Model.Report.Spatial.Posterior
public import UniqueCFT.Lattice.Report.Arc.CenterPoint

/-! Lift a zero of the reduced equation to the ambient chart and
read its true posterior. The input, the one-step output and the
conditional resampling law refer to one and the same arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D Null Spatial
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    (hu : L.state.PosteriorUnique)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] L.germ.Base)

def arcVector : A ⊗[ℝ] L.chart.E :=
  (L.chart.plane L.action).subtype.baseChange A (L.germ.arcPoint b z)

def arcInput : A ⊗[ℝ] Space P.menu.A := L.chart.embedArc (L.arcVector b z)

def arcReading : Arc.Reading b n P.menu.A := Arc.report b D (L.arcInput b z)

theorem arc_matches : (L.arcReading b z).Matches D (L.arcInput b z) :=
  Arc.report_matches _ _ _

theorem arc_admissible :
    L.chart.rotate.toLinearMap.baseChange A (L.arcVector b z) = L.arcVector b z ∧
    Resampling.RegularEnergy w a (L.arcInput b z) ∧
    (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w (L.arcInput b z) ∧
    ∀ d, (Cube.action.relabel L.action.act d).SymmetricRing w (L.arcInput b z) :=
  L.chart.admissible_ring L.action (L.germ.arcPoint b z)

variable (hz : coefficient b.residue.toLinearMap z = 0)
    (hf : Arc.taylorValue b z L.germ.drift = 0)

include hz

theorem arc_point : coefficient b.residue.toLinearMap (L.arcVector b z) = L.chart.x :=
  L.chart.ambient_base L.action L.mem b _ (L.germ.arc_residue b z hz)

theorem arc_code : Resampling.realPart b (L.arcInput b z) = L.state.code :=
  L.chart.embed_base b _ (L.arc_point b z hz)

theorem arc_solved : Arc.Posterior.Solved w a (L.arcInput b z) (L.arcReading b z) :=
  L.chart.report_solved b _ (L.arc_point b z hz) L.input
    (L.arc_admissible b z).2.1 L.spectral.odd

include hu in
theorem arc_unique :
    Arc.UniqueStationary (Arc.Posterior.reverse w a (L.arcInput b z) (L.arcReading b z)) :=
  hu (L.arc_code b z hz) (L.arc_matches b z) (L.arc_solved b z hz)

include hf

theorem arc_fixed :
    Arc.taylorValue b (L.arcVector b z) L.chart.R = L.arcVector b z ∧
    Arc.taylorValue b (L.arcVector b z) L.chart.raw = L.arcVector b z ∧
    Arc.Posterior.CellLaw w a (L.arcInput b z) (L.arcInput b z) (L.arcReading b z) :=
  L.chart.fixedArc L.action L.mem L.input L.spectral.odd b _ (L.germ.arc_residue b z hz)
    (L.germ.arc_fixed b z hz L.analytic hf)

theorem arc_word :
    Arc.Posterior.WordLaw w a (L.arcInput b z) (L.arcInput b z) (L.arcReading b z) :=
  (L.arc_fixed b z hz hf).2.2.word (L.arc_solved b z hz)

end UniqueCFT.Report.Radial.CubeChart
end
