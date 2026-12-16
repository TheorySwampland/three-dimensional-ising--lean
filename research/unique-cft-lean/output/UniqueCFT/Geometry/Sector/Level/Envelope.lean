module

public import UniqueCFT.Geometry.Sector.Level.Trim
public import UniqueCFT.Geometry.Sector.Level.Refine

/-! The upper staircase takes the larger neighboring price at a
cut. As a finite closed cover is locally refined, no new cell can
appear in a sufficiently small neighborhood of the prescribed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

namespace Mesh

variable {m : ℕ}

variable {F : ℝ → ℝ} {c d x y : ℝ}

def star (m : ℕ) (x : ℝ) : Set ℝ := {y | ∃ i : Index m, x ∈ cell i ∧ y ∈ cell i}

def roof (m : ℕ) (F : ℝ → ℝ) (x : ℝ) : ℝ := sSup (F '' star m x)

def height (F : ℝ → ℝ) (i : Index m) := sSup (F '' cell i)

theorem star_self (hm : 0 < m) (x : ℝ) : x ∈ star m x := by
  obtain ⟨i,h⟩ := covers hm x
  exact ⟨i,h,h⟩

theorem star_smaller (hm : 0 < m) (x : ℝ) : star (2*m) x ⊆ star m x := by
  rintro y ⟨i,hx,hy⟩
  exact ⟨_,cell_subset hm i hx,cell_subset hm i hy⟩

theorem star_eq (hm : 0 < m) {i : Index m} (hx : x ∈ zone i) : star m x = cell i := by
  apply Set.Subset.antisymm
  · rintro y ⟨j,hj,hy⟩
    rwa [unique hm hx hj]
  exact fun y hy => ⟨i,zone_subset i hx,hy⟩

theorem roof_fits (hm : 0 < m) (F : ℝ → ℝ) : (grid hm).Fits (roof m F) (@height m F) := by
  intro i x hx
  rw [roof,height,star_eq hm (show x ∈ zone i from hx)]

theorem price_range (hf : ∀ y, F y ∈ Icc c d) {A : Set ℝ} (ha : A.Nonempty) :
    sSup (F '' A) ∈ Icc c d := by
  obtain ⟨x,hx⟩ := ha
  have h : d ∈ upperBounds (F '' A) := by
    rintro _ ⟨u,_,rfl⟩
    exact (hf u).2
  have hm : F x ∈ F '' A := mem_image_of_mem _ hx
  exact ⟨(hf x).1.trans (le_csSup ⟨d,h⟩ hm),csSup_le ⟨_,hm⟩ h⟩

theorem height_range (hm : 0 < m) (hf : ∀ y, F y ∈ Icc c d) (i : Index m) :
    height F i ∈ Icc c d :=
  price_range hf ((zone_nonempty hm i).mono (zone_subset i))

theorem star_price (hf : ∀ y, F y ∈ Icc c d) (hy : y ∈ star m x) : F y ≤ roof m F x := by
  refine le_csSup ⟨d,?_⟩ (mem_image_of_mem F hy)
  rintro _ ⟨z,_,rfl⟩
  exact (hf z).2

theorem roof_le (hm : 0 < m) {b : ℝ} (h : ∀ y ∈ star m x, F y ≤ b) : roof m F x ≤ b := by
  refine csSup_le ⟨_,mem_image_of_mem F (star_self hm x)⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

theorem roof_refines (hm : 0 < m) (hf : ∀ y, F y ∈ Icc c d) : roof (2*m) F ≤ roof m F :=
  fun x => roof_le (by positivity) fun _ hy => star_price hf (star_smaller hm x hy)

theorem roof_band (hm : 0 < m) (hf : ∀ y, F y ∈ Icc c d) : Band c d (roof m F) := by
  refine ⟨?_, fun x => price_range hf ⟨x,star_self hm x⟩⟩
  intro x b hb
  have he : ∀ᶠ z in 𝓝 x, ∀ i : Index m, z ∈ cell i → x ∈ cell i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x ∈ cell i
    · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [(closed_cell i).isOpen_compl.mem_nhds hi] with z hz
    exact fun h => False.elim (hz h)
  filter_upwards [he] with z hz
  apply lt_of_le_of_lt _ hb
  apply roof_le hm
  rintro y ⟨i,hz',hy⟩
  exact star_price hf ⟨i,hz i hz',hy⟩

end Mesh

end UniqueCFT.Geometry.Sector.Level
end
