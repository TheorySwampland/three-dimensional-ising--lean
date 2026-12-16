module

public import UniqueCFT.Lattice.GermJoin.Tile
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith

/-! Choose a single mesh for any compact part of an open cover. The
mesh is fixed before choosing the inward displacement used to make
the tile family separated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Germ

open Metric Set Bornology

variable {K U Γ : Set ℂ} {P : Set ℂ → Prop} {l η : ℝ}

theorem tile_subset_ball (hl : 0 < l) {z : ℂ} {i : PlaneSite} (hi : index l z = i) :
    tile l 0 i ⊆ ball z (3 * l) := by
  intro x hx
  have hz := dist_index hl z
  rw [hi] at hz
  have hd := mem_tile.mp hx
  rw [sub_zero] at hd
  apply mem_ball.mpr
  apply (dist_of_lift x z).trans_lt
  linarith only [hl, hd, hz, dist_triangle_right (lift x) (lift z) (lift (center l i))]

/-- Every full tile meeting the compact set is contained in one of
the indicated open sets. -/
theorem exists_tile_cover (hK : IsCompact K) (hP : ∀ x ∈ K, ∃ V, IsOpen V ∧ x ∈ V ∧ P V) :
    ∃ l : ℝ, ∃ hl : 0 < l, ∀ i ∈ cells hK.isBounded hl, ∃ V, tile l 0 i ⊆ V ∧ P V := by
  let C := {V : Set ℂ | IsOpen V ∧ P V}
  have hc : K ⊆ ⋃₀ C := by
    intro x hx
    obtain ⟨V, ho, hv, hp⟩ := hP x hx
    exact mem_sUnion.mpr ⟨V, ⟨ho, hp⟩, hv⟩
  obtain ⟨d, hd, hh⟩ := lebesgue_number_lemma_of_metric_sUnion (c := C) hK (fun _ h => h.1) hc
  let l := d / 3
  have hl : 0 < l := by unfold l; positivity
  refine ⟨l, hl, ?_⟩
  intro i hi
  obtain ⟨z, hz, he⟩ := (mem_cells hK.isBounded hl).mp hi
  obtain ⟨V, hv, hs⟩ := hh z hz
  refine ⟨V, (tile_subset_ball hl he).trans ?_, hv.2⟩
  rwa [show 3 * l = d by unfold l; ring]

/-- A compact union of full tiles covers the compact set and remains
inside U. Every individual tile admits the requested local reading. -/
theorem exists_inner_tiles (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ball x d ⊆ U ∧ P (ball x d)) :
    ∃ l : ℝ, ∃ hl : 0 < l,
      K ⊆ patches (cells hK.isBounded hl) l 0 ∧
      patches (cells hK.isBounded hl) l 0 ⊆ U ∧
      ∀ i ∈ cells hK.isBounded hl, ∃ V, tile l 0 i ⊆ V ∧ P V := by
  obtain ⟨l, hl, h⟩ := exists_tile_cover (P := fun V => V ⊆ U ∧ P V) hK (by
    intro x hx
    obtain ⟨d, hd, hs, hp⟩ := hloc x hx
    exact ⟨ball x d, isOpen_ball, mem_ball_self hd, hs, hp⟩)
  refine ⟨l, hl, patches_cover _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hg⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, hin, hu, _⟩ := h i hi
    exact hu (hin hg)
  · intro i hi
    obtain ⟨V, hv, _, hp⟩ := h i hi
    exact ⟨V, hv, hp⟩

theorem patches_subset (s : Finset PlaneSite) (l : ℝ) (hη : 0 ≤ η) :
    patches s l η ⊆ patches s l 0 := by
  intro x hx
  obtain ⟨i, hi, hg⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i, hi, tile_subset hη _ _ hg⟩

/-- Removing the frontier of U together with the chosen seam gives
a compact subset of the actual interior, even when U is not open. -/
theorem inside_of_away {x : ℂ} (hη : 0 < η)
    (hx : x ∈ closure U \ thickening η (frontier U ∪ Γ)) :
    x ∈ interior U ∧ x ∉ Γ := by
  have he : x ∉ frontier U ∪ Γ := fun h => hx.2 (self_subset_thickening hη _ h)
  exact ⟨by_contra fun hn => he (.inl ⟨hx.1, hn⟩), fun hg => he (.inr hg)⟩

end UniqueCFT.Narrow.Germ
end
