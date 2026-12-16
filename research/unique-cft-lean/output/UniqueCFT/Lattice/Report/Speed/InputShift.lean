module

public import UniqueCFT.Lattice.Report.Speed.Extend
public import UniqueCFT.Lattice.Report.Speed.Continuity
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Translate the two reverse readings throughout the closed input
domain. Equality and decay require continuity only on this domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A}

theorem inputs_eq (hu : u ∈ D.inputs) {f g : Space P.menu.A → ℝ}
    (hf : ContinuousOn f D.inputs) (hg : ContinuousOn g D.inputs)
    (he : ∀ {s : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)},
      D.Realized W Y → f (W.radial w a) = g (W.radial w a)) : f u = g u := by
  refine (closure_minimal ?_
    ((show IsClosed D.inputs from isClosed_closure).isClosed_eq hf hg) hu).2
  rintro _ ⟨s,W,Y,hy,rfl⟩
  exact ⟨subset_closure ⟨s,W,Y,hy,rfl⟩,he hy⟩

theorem inputs_decay (hu : u ∈ D.inputs) {r C : ℝ}
    {f : Space P.menu.A → (Site → P.menu.A) → ℝ}
    (hc : ∀ x, ContinuousOn (fun v => f v x) D.inputs)
    (he : ∀ {s : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)},
      D.Realized W Y → Projection.Decay r C (f (W.radial w a))) :
    Projection.Decay r C (f u) := by
  refine Projection.Decay.of_closure hu hc ?_
  rintro _ ⟨_,_,_,hy,rfl⟩
  exact he hy

theorem input_source_shift (hu : u ∈ D.inputs) (h : Space P.menu.A)
    (j i : Site) (x : Site → P.menu.A) :
    D.reverse u (source w a h (j+n • i)) x =
      D.reverse u (source w a h j) (Projection.shift i x) := by
  have hb (k : Site) := source_boxBound w a h k (n := latticeRadius k)
    (mem_box_iff_latticeRadius_le.mpr le_rfl)
  refine D.inputs_eq hu (D.reverse_continuous x (hb (j+n • i)))
    (D.reverse_continuous (Projection.shift i x) (hb j)) ?_
  intro s W Y hy
  exact (hy.source_shift h j i x).trans (hy.reverse_eq _ (hb j)).symm

theorem input_rule_shift (hu : u ∈ D.inputs) (h : Space P.menu.A) (i : Site)
    (x : Site → P.menu.A) :
    D.reverse u (D.response x u h i) x =
      D.reverse u (D.response (Projection.shift i x) u h 0) (Projection.shift i x) := by
  refine D.inputs_eq hu (D.response_continuous x h i)
    (D.response_continuous (Projection.shift i x) h 0) ?_
  intro s W Y hy
  exact (hy.response_shift h i x).trans (congrFun (hy.rule_reverse h) (Projection.shift i x)).symm

end UniqueCFT.Report.Radial.Step
end
