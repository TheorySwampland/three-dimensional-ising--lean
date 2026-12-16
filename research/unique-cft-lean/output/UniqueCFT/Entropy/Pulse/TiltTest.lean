module

public import UniqueCFT.Entropy.Pulse.TiltMotion

/-!
# Repair of the open annulus in a local chart

A second, wider window controls all causal contacts from the annulus.
Such a contact on the graph either belongs to one of the two available
tests or lies on the unchanged flat part of the seam.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {T : VonNeumannAlgebra H} {U : Set Point} {b c : ℝ}

theorem HorizontalRemoval.first_flat (hh : HorizontalRemoval N)
    (hf : ∀ y, y ∉ Icc b c → s.g y = 0) (ho : IsOpen U)
    (hU : N.alg (s.upper ∩ U) ≤ T) (hV : N.alg (region s.g ∩ U) ≤ T)
    {x : ℝ} (hx : x ∉ Icc b c) (hu : (0,x,s.g x) ∈ U) :
    (0,x,s.g x) ∈ N.localRegion T := by
  obtain ⟨A,hA,hp,ht⟩ := flat_section s.g_cont s.g_out hf hx
  rw [hf x hx] at hu ⊢
  have hw := hA.inter (ho.preimage continuous_plane)
  have hz : (⟨x,0⟩ : ℂ) ∈ A ∩ plane ⁻¹' U := ⟨hp,hu⟩
  refine ⟨_,isOpen_develop hw,?_,hh 0 _ _ hw ?_⟩
  · change (⟨x,0⟩ : ℂ) ∈ plane ⁻¹' develop (A ∩ plane ⁻¹' U)
    rwa [plane_develop]
  rintro z ⟨hz,hu⟩ hn
  rcases hn.lt_or_gt with h | h
  · have he : plane z ∈ s.upper := by
      simpa only [shiftRail,sub_zero,Rails.upper] using (ht z hz).2 h
    exact ⟨_,s.open_upper.inter ho,⟨he,hu⟩,hU⟩
  have he : plane z ∈ region s.g := by simpa only [shiftRail,sub_zero] using (ht z hz).1 h
  exact ⟨_,(isOpen_region _).inter ho,⟨he,hu⟩,hV⟩

variable {f : Slice}

theorem Pushes.local_point (h : Pushes N F) (hp : Propagates N)
    {p : Point} (he : ∀ q ∈ f.graph, ¬spacelike p q → F q ∈ N.localRegion T) :
    F p ∈ N.localRegion T := by
  have h₁ := (N.isOpen_localRegion T).preimage F.continuous
  have h₂ := f.open_causal h₁
  have hi := h _ _ h₂ h₁ (hp f _ _ h₂ h₁ fun _ hu => hu)
  exact ⟨_,F.isOpenMap _ h₂,⟨p,he,rfl⟩,hi.trans
    ((N.mono (image_preimage_subset _ _)).trans (N.localRegion_le _))⟩

theorem Pushes.local_annulus (h : Pushes N F)
    (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hp : Propagates N) (hh : HorizontalRemoval N)
    (hf : ∀ y, y ∉ Icc b c → s.g y = 0) (ho : IsOpen U)
    (hU : N.alg (s.upper ∩ U) ≤ T) (hV : N.alg (region s.g ∩ U) ≤ T)
    {A K : Set ℂ} (ha : IsOpen A)
    (he : F.symm '' s.firstEdge ⊆ f.graph)
    (hw : ∀ z ∈ A, ∀ q ∈ f.graph, ¬spacelike (plane z) q → F q ∈ U)
    (hk : ∀ x ∈ Icc b c, F.symm (0,x,s.g x) ∈ develop K) :
    N.alg (F '' develop (A \ closure K)) ≤ T := by
  apply h.from_plane hp (ha.sdiff isClosed_closure)
  rintro z ⟨hz,hn⟩
  refine h.local_point (f := f) hp ?_
  intro q hq hq'
  have hu := hw z hz q hq hq'
  by_cases hq₀ : F q ∈ s.firstEdge
  · obtain ⟨x,hx⟩ := hq₀
    change (0,x,s.g x) = F q at hx
    have hx' : F.symm (0,x,s.g x) = q := by rw [hx,F.symm_apply_apply]
    have hc : x ∉ Icc b c := by
      intro hxc
      have h₀ := hk x hxc
      rw [hx'] at h₀
      exact hn (subset_closure (h₀ (mem_shadow.mpr fun ht => hq' (space_symm ht))))
    rw [← hx] at hu ⊢
    exact hh.first_flat hf ho hU hV hc hu
  have hs : ∀ x, spacelike (F q) (0,x,s.g x) := by
    intro x
    have h₁ := he (mem_image_of_mem F.symm (show (0,x,s.g x) ∈ s.firstEdge from ⟨x,rfl⟩))
    have hn' : q ≠ F.symm (0,x,s.g x) := by
      intro heq
      exact hq₀ ⟨x,by rw [heq,F.apply_symm_apply]⟩
    have hv := (hF _ _).mpr (f.separate hq h₁ hn')
    rwa [F.apply_symm_apply] at hv
  rcases s.in_one_side hs with hv | hv
  · exact ⟨_,s.open_upper.inter ho,⟨hv,hu⟩,hU⟩
  exact ⟨_,(isOpen_region _).inter ho,⟨hv,hu⟩,hV⟩

end UniqueCFT.Entropy.Pulse
end
