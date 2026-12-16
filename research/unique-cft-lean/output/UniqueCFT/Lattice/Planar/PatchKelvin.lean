module

public import UniqueCFT.Geometry.Kelvin
public import UniqueCFT.Lattice.Planar.Transform

/-!
Planar patches transform under spherical inversion when their closed
windows avoid the pole. A rectifiable cover may have spurious connecting
segments through zero. Extend inversion from the closed window before
composing the covering curve, so those segments need no control.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open UniqueCFT.Geometry Set Bornology

theorem Narrow.CurveCover.kelvin {U : Set ℂ} (h : CurveCover (frontier U))
    (ho : IsOpen U) (hb : IsBounded U) (hz : 0 ∉ closure U) :
    CurveCover (frontier (Kelvin.inv ⁻¹' U)) := by
  rw [Kelvin.frontier_preimage ho hb hz,← Kelvin.image_eq]
  obtain ⟨_,hl⟩ := Kelvin.lipschitz_closure hz
  obtain ⟨f,hf,he⟩ := hl.extend_finite_dimension
  obtain ⟨γ,u,v,hu,hγ,hc⟩ := h
  refine ⟨f ∘ γ,u,v,hu,hf.comp_boundedVariationOn hγ,?_⟩
  rintro _ ⟨z,hz',rfl⟩
  obtain ⟨s,hs,rfl⟩ := hc hz'
  exact ⟨s,hs,(he (frontier_subset_closure hz')).symm⟩

namespace Entropy.Planar.Patch

variable (i : Patch) (h : 0 ∉ closure i.window)

theorem avoids_core (h : 0 ∉ closure i.window) : 0 ∉ closure i.core :=
  fun hp => h (closure_mono i.inside hp)

def kelvin (h : 0 ∉ closure i.window) : Patch where
  core := Kelvin.inv ⁻¹' i.core
  window := Kelvin.inv ⁻¹' i.window
  nonempty := by rw [← Kelvin.image_eq]; exact i.nonempty.image _
  open_core := Kelvin.open_preimage i.open_core (i.avoids_core h)
  open_window := Kelvin.open_preimage i.open_window h
  bounded := Kelvin.bounded_preimage h
  buffer := by
    rw [Kelvin.closure_preimage i.bounded_core (i.avoids_core h)]
    exact preimage_mono i.buffer
  core_cover := i.core_cover.kelvin i.open_core i.bounded_core (i.avoids_core h)
  window_cover := i.window_cover.kelvin i.open_window i.bounded h

theorem kelvin_core : (i.kelvin h).core = Kelvin.inv ⁻¹' i.core := rfl

theorem kelvin_window : (i.kelvin h).window = Kelvin.inv ⁻¹' i.window := rfl

theorem kelvin_ring : (i.kelvin h).ring = Kelvin.inv ⁻¹' i.ring := rfl

theorem kelvin_closure_core : closure (i.kelvin h).core = Kelvin.inv ⁻¹' closure i.core :=
  Kelvin.closure_preimage i.bounded_core (i.avoids_core h)

theorem kelvin_closure_window : closure (i.kelvin h).window = Kelvin.inv ⁻¹' closure i.window :=
  Kelvin.closure_preimage i.bounded h

theorem kelvin_avoids : 0 ∉ closure (i.kelvin h).window :=
  Kelvin.zero_notMem i.bounded h

theorem kelvin_in {U : Set ℂ} :
    closure (i.kelvin h).window ⊆ Kelvin.inv ⁻¹' U ↔ closure i.window ⊆ U := by
  rw [i.kelvin_closure_window h]
  exact preimage_subset_preimage_iff (by
    rw [Kelvin.involutive.surjective.range_eq]
    exact subset_univ _)

theorem kelvin_kelvin : (i.kelvin h).kelvin (i.kelvin_avoids h) = i :=
  ext (Kelvin.preimage_preimage i.core) (Kelvin.preimage_preimage i.window)

theorem kelvin_surjective (j : Patch) (hj : 0 ∉ closure j.window) :
    ∃ (i : Patch) (hi : 0 ∉ closure i.window), i.kelvin hi = j :=
  ⟨j.kelvin hj,j.kelvin_avoids hj,j.kelvin_kelvin hj⟩

end Entropy.Planar.Patch
end UniqueCFT
end
