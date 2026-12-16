module

public import UniqueCFT.Geometry.Pulse.TailContact
public import UniqueCFT.Entropy.Pulse.CircleRemoval
public import UniqueCFT.Entropy.Pulse.FlatDual

/-! Propagation across the two circular seams of the capped channel.
The common graph contains both tails, so points outside the capped
part of the graph can be treated by the planar circle-cover theorem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set Metric
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {a L : ℝ} {s : Rails a L}

theorem plane_channel_of_circles (hc : CircleCover (planeNet N) (a/2))
    {z : ℂ} (hz : z ∈ band a) (hv : plane z ∈ s.channel) :
    plane z ∈ N.localRegion (N.alg (s.capped ∪ tails a L)) := by
  have ho : IsOpen (band a) := (open_above 0).inter (open_below a)
  refine two_circle_removal hc (c := ⟨0,a/2⟩) (d := ⟨L,a/2⟩)
    (ho.inter (s.open_channel.preimage continuous_plane)) ?_ ⟨hz,hv⟩
  rintro y ⟨hy,ht⟩ hl hr
  rcases cap_or_tail hy hl hr with he | he
  · exact ⟨_,s.open_capped,Rails.plane_capped ht he,N.mono subset_union_left⟩
  · have hp : plane y ∈ tails a L := by
      change y ∈ plane ⁻¹' develop (tailWindow a L)
      rwa [plane_develop]
    exact ⟨_,open_tails a L,hp,N.mono subset_union_right⟩

theorem Propagates.tails_of_circles (h : Propagates N)
    (hc : CircleCover (planeNet N) (a/2)) (hs : s.Guarded) :
    N.alg s.channel ≤ N.alg (s.capped ∪ tails a L) := by
  obtain ⟨f,hf,ht⟩ := hs.exists_slice_with_tails
  refine le_trans (h f _ _ s.open_channel (N.isOpen_localRegion _) ?_) (N.localRegion_le _)
  intro p hp q hq hn
  have hb : q.1 ∈ Ioo 0 a :=
    ⟨Rails.above_of_causal hf hq hp.1 hn,Rails.below_of_causal hf hq hp.2 hn⟩
  have hv := Rails.graph_channel hf hq hb
  rcases Rails.graph_capped_or_plane ht hq hv with hu | ⟨z,_,rfl⟩
  · exact ⟨_,s.open_capped,hu,N.mono subset_union_left⟩
  · exact plane_channel_of_circles hc hb hv

theorem Propagates.capSeams (h : Propagates N)
    (hc : CircleCover (planeNet N) (a/2)) (hh : HorizontalRemoval N)
    (hu : ∀ i : Rails a L, i.Guarded → ∀ x ∈ Icc 0 L,
      (0,x,i.g x) ∈ N.localRegion (N.alg (i.channel ∪ i.upper)))
    (hl : ∀ i : Rails a L, i.Guarded → ∀ x ∈ Icc 0 L,
      (a,x,i.k x) ∈ N.localRegion (N.alg (i.channel ∪ i.lower))) :
    CapSeams N a L where
  tails _ hi := h.tails_of_circles hc hi
  upper i hi := h.upper_of_compact hh hi
    (fun x hx => i.g_out x (fun he => hx (Ioo_subset_Icc_self he))) (hu i hi)
  lower i hi := h.lower_of_compact hh hi
    (fun x hx => i.k_out x (fun he => hx (Ioo_subset_Icc_self he))) (hl i hi)

end UniqueCFT.Entropy.Pulse
end
