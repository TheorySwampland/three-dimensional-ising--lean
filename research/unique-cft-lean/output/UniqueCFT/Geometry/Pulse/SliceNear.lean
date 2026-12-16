module

public import UniqueCFT.Geometry.Pulse.SlicePatch
public import UniqueCFT.Geometry.Pulse.SliceCausal
import Mathlib.Tactic.Linarith

/-!
# Localized matching of a bounded-time seam

Only projections meeting a two-time-width expansion of the designated
compact window have to stay inside the outer frame. This permits an
unbounded seam to be handled in a bounded tilted chart.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Metric Set

variable {E : Set Point} {B K : Set ℂ} {M : ℝ}

theorem fit_near (f : Slice) (he : E ⊆ f.graph) (hc : IsClosed E) (hM : 0 ≤ M)
    (ht : ∀ p ∈ E, |time p| ≤ M) (ho : IsOpen B) (hk : IsCompact K) (hi : K ⊆ B)
    (ha : ∀ p ∈ E, ∀ z ∈ shadow p, ∀ y ∈ K, dist z y ≤ 2*M → z ∈ B) :
    ∃ g : Slice, E ⊆ g.graph ∧
      {q ∈ g.graph | ∃ p ∈ develop K, ¬spacelike p q} ⊆ develop B := by
  let T := cthickening (2*M) K \ B
  have h₂ := mul_nonneg zero_le_two hM
  have hT : IsCompact T := hk.cthickening.diff ho
  have hs : ∀ p ∈ E, ∀ z ∈ T, spacelike p (plane z) := by
    rintro p hp z ⟨hz,hn⟩
    rw [hk.cthickening_eq_biUnion_closedBall h₂] at hz
    obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp hz
    exact of_not_not fun h => hn (ha p hp z (mem_shadow.mpr h) y hy (mem_closedBall.mp hd))
  obtain ⟨g,hg,hw,hb⟩ := f.patch_zero he hc hM ht hT hs
  refine ⟨g,hg,?_⟩
  rintro q ⟨hq,p,hp,hpq⟩ z hz
  by_contra hn
  have h : ¬ Disjoint K (shadow q) := fun hd =>
    hpq (spacelike_develop hd hp (show q ∈ develop (shadow q) from Subset.rfl))
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
  have hv : |time q| ≤ M := by rw [← hq]; exact hb _
  have hz' : z ∈ T := by
    refine ⟨?_,hn⟩
    rw [hk.cthickening_eq_biUnion_closedBall h₂]
    refine mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr ?_⟩
    have hh := dist_triangle z (position q) y
    rw [dist_comm (position q) y] at hh
    linarith only [hh,hv,(show dist z (position q) ≤ |time q| from hz),
      (show dist y (position q) ≤ |time q| from hy')]
  have heq : q = plane z :=
    of_not_not fun h => mem_shadow.mp hz (g.separate hq (hw ⟨_,hz',rfl⟩) h)
  rw [heq] at hpq
  exact hn (hi (hp (mem_shadow.mpr hpq)))

end UniqueCFT.Geometry.Pulse.Slice
end
