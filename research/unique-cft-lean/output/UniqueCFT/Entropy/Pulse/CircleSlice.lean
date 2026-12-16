module

public import UniqueCFT.Entropy.Pulse.CircleRemoval
public import UniqueCFT.Entropy.Pulse.Propagation
public import UniqueCFT.Geometry.Pulse.SliceCausal

/-! Local generation on a spacelike graph away from one circular
seam in any inertial frame. At each seam point a small horizontal
disk is tested in the frame of the seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set Metric
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {R : ℝ} {U B : Set Point} {T : VonNeumannAlgebra H}

theorem Propagates.local_of_causal (hp : Propagates N) (f : Slice) {p : Point}
    (h : ∀ q ∈ f.graph, ¬spacelike p q → q ∈ N.localRegion T) :
    p ∈ N.localRegion T := by
  let A := {x | ∀ q ∈ f.graph, ¬spacelike x q → q ∈ N.localRegion T}
  have ha : IsOpen A := f.open_causal (N.isOpen_localRegion _)
  exact ⟨A, ha, h, (hp f A _ ha (N.isOpen_localRegion _)
    (fun _ hx => hx)).trans (N.localRegion_le _)⟩

theorem propagate_moved_circle (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (f : Slice) (F : Point ≃ₜ Point) (u : Motion H)
    (hi : ∀ U, IsOpen U → conjugate u (N.alg U) = N.alg (F '' U))
    (hs : ∀ z w : ℂ, z ≠ w → spacelike (F (plane z)) (F (plane w)))
    (ho : IsOpen U) (hb : IsOpen B)
    (hcau : ∀ p ∈ U, ∀ q ∈ f.graph, ¬spacelike p q → q ∈ B)
    (he : ∀ q ∈ f.graph ∩ B, q ∉ F '' (plane '' sphere 0 R) → q ∈ N.localRegion T) :
    N.alg U ≤ T := by
  let A := (F ∘ plane) ⁻¹' {p | ∀ q ∈ f.graph, ¬spacelike p q → q ∈ B}
  have ha : IsOpen A := (f.open_causal hb).preimage (F.continuous.comp continuous_plane)
  have hfull : ∀ z ∈ A, z ∉ sphere 0 R → plane z ∈ N.localRegion (conjugate u⁻¹ T) := by
    intro z hz hne
    have hmem : F (plane z) ∈ N.localRegion T := by
      apply hp.local_of_causal f
      intro q hq hn
      apply he q ⟨hq, hz q hq hn⟩
      rintro ⟨_, ⟨w,hw,rfl⟩, rfl⟩
      exact hn (hs z w (fun heq => hne (heq.symm ▸ hw)))
    obtain ⟨W, hw, hzW, hwt⟩ := hmem
    refine ⟨F ⁻¹' W, hw.preimage F.continuous, hzW, conjugate_le.mp ?_⟩
    rw [hi _ (hw.preimage F.continuous)]
    exact (N.mono (image_preimage_subset _ _)).trans hwt
  refine (hp f _ _ ho (N.isOpen_localRegion T) ?_).trans (N.localRegion_le _)
  intro p hx q hy hn
  have hq := hcau p hx q hy hn
  by_cases h : q ∈ F '' (plane '' sphere 0 R)
  · obtain ⟨_, ⟨z,_,rfl⟩, rfl⟩ := h
    have hz : z ∈ A := f.graph_mem_causal hy hq
    obtain ⟨W, hw, hzW, hwt⟩ := circle_removal hc ha hfull hz
    refine ⟨F '' W, F.isOpenMap _ hw, mem_image_of_mem _ hzW, ?_⟩
    rw [← hi W hw]
    exact conjugate_le.mpr hwt
  exact he q ⟨hy,hq⟩ h

theorem propagate_circle (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (f : Slice) (ho : IsOpen U) (hb : IsOpen B)
    (hcau : ∀ p ∈ U, ∀ q ∈ f.graph, ¬spacelike p q → q ∈ B)
    (he : ∀ q ∈ f.graph ∩ B, q ∉ plane '' sphere 0 R → q ∈ N.localRegion T) :
    N.alg U ≤ T := by
  apply propagate_moved_circle hp hc f (Homeomorph.refl Point) 1 _ _ ho hb hcau
  · simpa using he
  · intro A _
    simp [conjugate_one]
  · exact fun z w hz => (spacelike_plane z w).mpr hz

end UniqueCFT.Entropy.Pulse
end
