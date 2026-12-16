module

public import UniqueCFT.Conformal.Radial.MarkRaw
public import UniqueCFT.Conformal.Radial.Essential
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! Move one of the two marks to the origin. Its partner is a bounded
field reading outside the intermediate ball and in a bounded window
of its own. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p m μ)
    {z : Grid} {A : ℝ} {v : Space μ}

def offset (z : Grid) : Site := mark z 1 - mark z 0

theorem offset_point (z : Grid) :
    latticePoint 1 (offset z) = latticePoint 1 (mark z 1) - latticePoint 1 (mark z 0) := by
  funext i
  simp [latticePoint,offset]

def distant (z : Grid) (v : Space μ) : Ambient μ :=
  shiftLp hμ (latticePoint 1 (offset z)) v.val

theorem raw_origin (u v : Space μ) (z : Grid) :
    raw hμ u v z = ⟪u.val,distant hμ z v⟫ := by
  rw [← (shiftLp hμ (latticePoint 1 (mark z 0))).inner_map_map,distant,shiftLp_add,
    offset_point,add_sub_cancel]
  rfl

theorem distant_local (z : Grid) (v : Space μ) :
    distant hμ z v ∈ localSpace μ (insideAt (latticePoint 1 (offset z)) 1) := by
  refine localSpace_mono μ ?_
    (shiftLp_local hμ (latticePoint 1 (offset z)) (below_inside μ v.property))
  rintro _ ⟨x,hx,rfl⟩
  simpa only [insideAt,Set.mem_ofPred_eq,add_sub_cancel_right] using
    (show radius x < 1 from hx)

theorem distant_outside (hz : 10 ≤ width z) (v : Space μ) :
    distant hμ z v ∈ localSpace μ (outside (8*(width z:ℝ))) := by
  refine localSpace_mono μ ?_ (distant_local hμ z v)
  intro x hx
  have hd : radius (x-latticePoint 1 (offset z)) < 1 := hx
  rw [radius_sub] at hd
  have hh := radius_triangle (latticePoint 1 (offset z)) x 0
  rw [sub_zero,sub_zero] at hh
  have he : radius (latticePoint 1 (offset z)) = distance z := by rw [offset_point]; rfl
  change 8*(width z:ℝ) < radius x
  linarith only [hd,hh,he,width_far hz]

theorem distant_bound (hv : Essential v A) (z : Grid) :
    ∀ᵐ X ∂μ.toMeasure, |distant hμ z v X| ≤ A := by
  let c := latticePoint 1 (offset z)
  filter_upwards [shift_ae hμ c v.val,(shift_preserving hμ c).quasiMeasurePreserving.ae hv]
    with X hx hy
  exact (congrArg abs hx).trans_le hy

theorem bounded_window (c : Point 2) : Bornology.IsBounded (insideAt c 1) :=
  isBounded_iff_forall_norm_le.mpr ⟨1+radius c,fun x hx =>
    (norm_le_euclidean_radius x).trans (show radius x < _ from insideAt_contained c 1 hx).le⟩

theorem bounded_unit : Bornology.IsBounded (inside 1) := by
  simpa using bounded_window 0

end UniqueCFT.Radial.Mark
end
