module

public import UniqueCFT.Lattice.Planar.SeamFinite
public import UniqueCFT.Lattice.Planar.SeamTile
import Mathlib.Tactic.Linarith

/-! The exterior intersection on an arbitrary grid of separated pieces.
Projection to the reference window is performed before shrinking the
gaps between tiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open QFTModel.Ising3D MeasureTheory Filter Set Coupling Narrow Narrow.Germ Metric

variable {μ : FieldLaw} (D : Records μ) (hs : D.system.Split)
    {i : Patch} {f : TemperedField → ℝ} {S : Set Patch}
    {l η : ℝ} {s : Finset PlaneSite}

include hs

/-- Every selected tile can be ignored simultaneously at any positive
inward margin. -/
theorem project_grid (hl : 0 < l) (hη : 0 < η) (ht : η < l / 2)
    (hcut : ∀ j ∈ s, ∀ p : Patch, closure p.window ⊆ tile l 0 j → p ∈ D.system.cuts i S)
    (hf : Integrable f μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm (i.window \ patches s l η)]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure := by
  choose P hp hw using Patch.covers_tile hη ht
  have hc (j : PlaneSite) (hj : j ∈ s) : P j ∈ D.system.cuts i S :=
    hcut j hj _ ((hw j).trans (tile_subset (half_pos hη).le _ _))
  have hh : patches s l η ⊆ ⋃ j ∈ s, (P j).core :=
    iUnion₂_mono fun j _ => hp j
  have he := D.ignore_in_window hs i (P := P) (s := s)
    (fun j hj => (P j).inside.trans (hc j hj).2)
    (fun _ _ _ _ hij => Patch.separated_tiles hl hη hw hij) hf
    (fun j hj => hx ⟨P j, hc j hj⟩)
  exact he.mono (localGerm_mono (sdiff_subset_sdiff Subset.rfl hh))

/-- Shrinking the margins at fixed mesh leaves one finite set of grid
lines. No estimate has to be uniform in the number of cells. -/
theorem project_grid_gap {K : Set ℂ} (hK : IsCompact K) (hl : 0 < l)
    (hcut : ∀ j ∈ cells hK.isBounded hl,
      ∀ p : Patch, closure p.window ⊆ tile l 0 j → p ∈ D.system.cuts i S)
    (hf : Integrable f μ.toMeasure)
    (hx : ∀ j : ↥(D.system.cuts i S), AEStronglyMeasurable[localGerm j.val.coreᶜ] f μ.toMeasure)
    (δ : ℝ) (hδ : 0 < δ) :
    AEStronglyMeasurable[localGerm (thickening δ
      ((i.window \ patches (cells hK.isBounded hl) l 0) ∪ seams hK.isBounded hl))]
      (μ.toMeasure[f * D.q i | localGerm i.window]) μ.toMeasure := by
  let ε := min δ (l / 4)
  have hε : 0 < ε := lt_min hδ (by linarith)
  have hlt : ε < l / 2 := (min_le_right _ _).trans_lt (by linarith)
  apply (D.project_grid hs hl hε hlt hcut hf hx).mono
  apply localGerm_mono
  intro x hw
  by_cases he : x ∈ patches (cells hK.isBounded hl) l 0
  · have hr := patches_retreat hK.isBounded hl hlt (a := x) ⟨he, hw.2⟩
    exact thickening_subset_of_subset δ subset_union_right
      (thickening_mono (min_le_left δ (l / 4)) _ hr)
  · exact self_subset_thickening hδ _ (Or.inl ⟨hw.1, he⟩)

end UniqueCFT.Entropy.Planar.Records
end
