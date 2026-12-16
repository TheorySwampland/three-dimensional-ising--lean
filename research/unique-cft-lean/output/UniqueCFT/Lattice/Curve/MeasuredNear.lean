module

public import UniqueCFT.Lattice.Curve.MeasuredSite
public import UniqueCFT.Lattice.Strip.Window.Mixed.Near
public import UniqueCFT.Lattice.Strip.Window.Mixed.Rotation

/-! The finite record and the full spins can use different margins.
After rotation into the lattice frame, the classical test window
also contains the entire quantum core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Filter Set StripWindow.Mixed

variable {N a : ℕ → ℝ} {A L : Set ℂ} {ω : Circle × ℂ} {u : Planar.Patch}

theorem sampled_near (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hA : Window A) :
    Near a (sampled N ω A) (rotation ω.1 ⁻¹' A) := by
  intro W ho hi
  let f := (rotation ω.1).toHomeomorph
  have hj : closure A ⊆ f.symm ⁻¹' W := by
    intro z hz
    apply hi
    change f.symm z ∈ closure (f ⁻¹' A)
    rw [← f.preimage_closure,mem_preimage,f.apply_symm_apply]
    exact hz
  have he : (rotation ω.1) ⁻¹' (f.symm ⁻¹' W) = W := by
    change f ⁻¹' (f.symm ⁻¹' W) = W
    ext z
    rw [mem_preimage,mem_preimage,f.symm_apply_apply]
  rw [← he]
  refine within_of_margin hN ha hω (ho.preimage f.symm.continuous) hA.bounded hj ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact fun _ hz => (mem_magnify_iff hn).mp ((mem_sites (hA.magnify hn).bounded).mp hz)

def pulled (θ : Circle) (u : Planar.Patch) :=
  u.pull (f := (rotation θ).toHomeomorph) (rotation θ).symm.isometry.lipschitzWith

theorem pulled_disjoint {v : Planar.Patch}
    (hd : Disjoint (closure u.window) (closure v.window)) (θ : Circle) :
    Disjoint (closure (pulled θ u).window) (closure (pulled θ v).window) := by
  let f := (rotation θ).toHomeomorph
  change Disjoint (closure (f ⁻¹' u.window)) (closure (f ⁻¹' v.window))
  rw [← f.preimage_closure,← f.preimage_closure]
  exact hd.preimage (rotation θ)

theorem sampled_near_patch (hN : Tendsto N atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) (hω : ω.2 ∈ cell)
    (hA : Window A) (hL : Window L) (hu : A ⊆ u.core) (hw : closure (A ∪ L) ⊆ u.window) :
    Near a (sampled N ω A) (pulled ω.1 u).core ∧
    ∃ W : Set ℂ, (pulled ω.1 u).core ⊆ W ∧ closure W ⊆ (pulled ω.1 u).window ∧
      Near a (fun n => sampled N ω A n ∪ sampled N ω L n) W := by
  let f := (rotation ω.1).toHomeomorph
  refine ⟨(sampled_near hN ha hω hA).mono (preimage_mono hu),
    (pulled ω.1 u).core ∪ (f ⁻¹' (A ∪ L)),subset_union_left,?_,?_⟩
  · rw [closure_union,← f.preimage_closure]
    exact union_subset (pulled ω.1 u).buffer (preimage_mono hw)
  intro Z ho hi
  have hh := ((sampled_near hN ha hω (hA.union hL)).mono
    (show f ⁻¹' (A ∪ L) ⊆ (pulled ω.1 u).core ∪ f ⁻¹' (A ∪ L) from subset_union_right)) Z ho hi
  filter_upwards [hh,hN.eventually (eventually_gt_atTop 0)] with n hn hp
  have he : sampled N ω (A ∪ L) n = sampled N ω A n ∪ sampled N ω L n := by
    unfold sampled magnify
    rw [image_union]
    exact sites_union (hA.magnify hp).bounded (hL.magnify hp).bounded ω
  rwa [← he]

end UniqueCFT.ContactTransfer
end
