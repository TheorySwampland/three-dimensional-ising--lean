module

public import UniqueCFT.Geometry.RayCut.Region
public import UniqueCFT.Geometry.Wedge.Net
import Mathlib.Tactic.FunProp

/-!
# Cone cuts in inverse-radius coordinates

The common apex is the origin. Depth is minus the first null coordinate,
and height measures the vertical distance to the null boundary. A finite
height restriction is kept separately from the angular profile.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set

def price (p : Point) (y : ℝ) : ℝ :=
  (depth 0 p)⁻¹ + (y - p.2.1 / depth 0 p)^2 / height 0 p

def cone (F : Profile) : Set Point :=
  interior {p | 0 < depth 0 p ∧ 0 < height 0 p ∧ F ≤ price p}

def sector (F : Profile) (b : ℝ) : Set Point :=
  cone F ∩ {p | height 0 p < b}

theorem isOpen_cone (F : Profile) : IsOpen (cone F) := isOpen_interior

theorem cone_anti {F G : Profile} (h : F ≤ G) : cone G ⊆ cone F :=
  interior_mono fun _ hp => ⟨hp.1,hp.2.1,h.trans hp.2.2⟩

theorem sector_anti {F G : Profile} (h : F ≤ G) (b : ℝ) : sector G b ⊆ sector F b :=
  fun _ hp => ⟨cone_anti h hp.1, hp.2⟩

theorem cone_depth {F : Profile} {p : Point} (hp : p ∈ cone F) : 0 < depth 0 p :=
  (show 0 < depth 0 p ∧ 0 < height 0 p ∧ F ≤ price p from interior_subset hp).1

theorem cone_height {F : Profile} {p : Point} (hp : p ∈ cone F) : 0 < height 0 p :=
  (show 0 < depth 0 p ∧ 0 < height 0 p ∧ F ≤ price p from interior_subset hp).2.1

theorem cone_le {F : Profile} {p : Point} (hp : p ∈ cone F) : F ≤ price p :=
  (show 0 < depth 0 p ∧ 0 < height 0 p ∧ F ≤ price p from interior_subset hp).2.2

theorem height_continuous {p : Point} (hp : 0 < depth 0 p) : ContinuousAt (height 0) p := by
  have hn : 0 - p.1 ≠ 0 := hp.ne'
  unfold height depth
  fun_prop

theorem isOpen_sector (F : Profile) (b : ℝ) : IsOpen (sector F b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  exact Filter.inter_mem ((isOpen_cone _).mem_nhds hp.1)
    ((height_continuous (cone_depth hp.1)).preimage_mem_nhds (Iio_mem_nhds hp.2))

theorem sector_eq (F : Profile) (b : ℝ) :
    sector F b = interior {p | 0 < depth 0 p ∧ 0 < height 0 p ∧ height 0 p < b ∧ F ≤ price p} := by
  apply Subset.antisymm
  · exact interior_maximal (fun _ hp => ⟨cone_depth hp.1,cone_height hp.1,hp.2,cone_le hp.1⟩)
      (isOpen_sector _ _)
  · intro p hp
    refine ⟨?_, ?_⟩
    · exact (interior_mono (show {x | 0 < depth 0 x ∧ 0 < height 0 x ∧ height 0 x < b ∧ F ≤ price x}
        ⊆ {x | 0 < depth 0 x ∧ 0 < height 0 x ∧ F ≤ price x} from
          fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩)) hp
    exact (show 0 < depth 0 p ∧ 0 < height 0 p ∧ height 0 p < b ∧ F ≤ price p
      from interior_subset hp).2.2.1

end UniqueCFT.Geometry.Sector
end
