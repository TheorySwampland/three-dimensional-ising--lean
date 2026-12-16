module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Lattice.Planar.SeamLimit

/-! The standard three regions of a mixed measurement and the
core, collar and exterior of an open reference window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Narrow Set

variable {A P : Set ℂ}

theorem standard (ha : IsOpen A) (hp : IsOpen P)
    (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P)) (hd : Disjoint A P) :
    PlanePartition A P (closure (A ∪ P))ᶜ := by
  have hc := (ca.union cp).mono ((frontier_union_subset A P).trans
    (union_subset_union inter_subset_left inter_subset_right))
  refine ⟨ha,hp,isClosed_closure.isOpen_compl,hd,
    disjoint_left.mpr (fun _ hz h => h (subset_closure (.inl hz))),
    disjoint_left.mpr (fun _ hz h => h (subset_closure (.inr hz))),ca,cp,?_,?_⟩
  · rw [frontier_compl]
    exact hc.mono frontier_closure_subset
  · apply hc.mono
    intro z hz
    exact ⟨by_contra fun hn => hz (.inr hn),fun hi => hz (.inl (interior_subset hi))⟩

theorem collar (ha : IsOpen A) (hp : IsOpen P)
    (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P)) (hi : A ⊆ P) :
    PlanePartition A (P \ closure A) (closure P)ᶜ := by
  refine ⟨ha,hp.sdiff isClosed_closure,isClosed_closure.isOpen_compl,
    disjoint_left.mpr (fun _ hz h => h.2 (subset_closure hz)),
    disjoint_left.mpr (fun _ hz h => h (subset_closure (hi hz))),
    disjoint_left.mpr (fun _ hz h => h (subset_closure hz.1)),ca,
    cp.frontier_diff (ca.mono frontier_closure_subset),?_,?_⟩
  · rw [frontier_compl]
    exact cp.mono frontier_closure_subset
  · apply (ca.union cp).mono
    intro z hz
    by_cases he : z ∈ P
    · exact .inl ⟨by_contra fun hn => hz (.inl (.inr ⟨he,hn⟩)),
        fun hn => hz (.inl (.inl (interior_subset hn)))⟩
    exact .inr ⟨by_contra fun hn => hz (.inr hn),fun hn => he (interior_subset hn)⟩

theorem patch (u : Patch) :
    PlanePartition u.core (u.window \ closure u.core) (closure u.window)ᶜ :=
  collar u.open_core u.open_window u.core_cover u.window_cover u.inside

end UniqueCFT.Entropy.Planar.PlanePartition
end
