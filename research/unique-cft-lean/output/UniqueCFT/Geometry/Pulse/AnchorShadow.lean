module

public import UniqueCFT.Geometry.Pulse.Slice
public import UniqueCFT.Geometry.Pulse.Tilt
import Mathlib.Analysis.Convex.Topology

/-! If the whole boundary of a planar opening lies on the graph, then
the causal shadow on that graph of every point of the development stays
in the same development. The assertion is invariant under a change of
inertial chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set

variable {σ : Slice} {U : Set ℂ} {p q : Point} {V W : Set Point}

/-- A set that contains its causal trace on a given graph. -/
def StableOn (σ : Slice) (V : Set Point) : Prop :=
  ∀ p ∈ V, ∀ q ∈ σ.graph, ¬spacelike p q → q ∈ V

theorem StableOn.inter (hV : σ.StableOn V) (hW : σ.StableOn W) :
    σ.StableOn (V ∩ W) :=
  fun p hp q hq hn => ⟨hV p hp.1 q hq hn,hW p hp.2 q hq hn⟩

theorem develop_of_anchored (ho : IsOpen U) (hp : p ∈ develop U)
    (hn : ¬spacelike p q)
    (hb : ∀ z ∈ frontier U, q ≠ plane z → spacelike q (plane z)) :
    q ∈ develop U := by
  have h : IsPreconnected (shadow q) := (convex_closedBall _ _).isPreconnected
  have he : ¬Disjoint (shadow q) U := fun hd =>
    hn (spacelike_develop hd.symm hp (show q ∈ develop (shadow q) from Subset.rfl))
  refine h.subset_of_closure_inter_subset ho (not_disjoint_iff_nonempty_inter.mp he) ?_
  rintro z ⟨hz,hz'⟩
  by_contra hu
  have hf : z ∈ frontier U := by rw [ho.frontier_eq]; exact ⟨hz,hu⟩
  have hq : q = plane z := of_not_not fun h' => mem_shadow.mp hz' (hb z hf h')
  rw [hq] at hn
  exact hu (hp (mem_shadow.mpr hn))

theorem stable_develop (ho : IsOpen U) (hb : plane '' frontier U ⊆ σ.graph) :
    σ.StableOn (develop U) := by
  intro p hp q hq hn
  exact develop_of_anchored ho hp hn (fun _ hz =>
    σ.separate hq (hb (mem_image_of_mem _ hz)))

theorem stable_outside (hb : plane '' frontier U ⊆ σ.graph) :
    σ.StableOn (develop (closure U)ᶜ) := by
  apply stable_develop isClosed_closure.isOpen_compl
  rw [frontier_compl]
  exact (image_mono frontier_closure_subset).trans hb

theorem stable_chart {e : Point ≃ₜ Point}
    (he : ∀ x y, spacelike (e x) (e y) ↔ spacelike x y)
    (ho : IsOpen U) (hb : e '' (plane '' frontier U) ⊆ σ.graph) :
    σ.StableOn (e '' develop U) := by
  rintro _ ⟨p,hp,rfl⟩ q hq hn
  refine ⟨e.symm q,develop_of_anchored ho hp ?_ ?_,e.apply_symm_apply q⟩
  · rwa [← he,e.apply_symm_apply]
  · intro z hz hne
    rw [← he,e.apply_symm_apply]
    exact σ.separate hq (hb (mem_image_of_mem _ (mem_image_of_mem _ hz)))
      (fun h => hne (by rw [h,e.symm_apply_apply]))

theorem stable_tilt {t c : ℝ} {ht : 0 < t}
    (ho : IsOpen U) (hb : tilt ht c '' (plane '' frontier U) ⊆ σ.graph) :
    σ.StableOn (tilt ht c '' develop U) :=
  stable_chart (tilt_spacelike ht c) ho hb

end UniqueCFT.Geometry.Pulse.Slice
end
