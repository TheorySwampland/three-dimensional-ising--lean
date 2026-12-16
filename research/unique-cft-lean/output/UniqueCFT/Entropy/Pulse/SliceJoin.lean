module

public import UniqueCFT.Geometry.Pulse.SliceRegion
public import UniqueCFT.Entropy.Pulse.RailJoin
public import UniqueCFT.Entropy.Pulse.Propagation

/-!
# Recovering the opposite commutant by local removal of a single seam

On the common graph all causal contacts of the inward wedge lie on
its own side. The only graph points missed by the two open pieces are
the points of one seam. The hypotheses below separate propagation from
the local assertion of seam removal.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L}

theorem Propagates.upper (h : Propagates N) (hs : s.Guarded)
    (he : ∀ x, (0,x,s.g x) ∈ N.localRegion (N.alg (s.channel ∪ s.upper))) :
    N.alg s.lowerInterior ≤ N.alg (s.channel ∪ s.upper) := by
  obtain ⟨f,hf⟩ := hs.exists_slice
  have ho : IsOpen s.lowerInterior :=
    (isOpen_opposite _).preimage (continuous_shiftRail _)
  refine le_trans (h f _ _ ho (N.isOpen_localRegion _) ?_) (N.localRegion_le _)
  intro p hp q hq hn
  have hv := Rails.below_of_causal hf hq hp hn
  rcases lt_trichotomy q.1 0 with h₁ | h₁ | h₁
  · exact ⟨_,s.open_upper,Rails.graph_upper hf hq h₁,N.mono subset_union_right⟩
  · simpa only [← Rails.graph_at_upper hf hq h₁] using he q.2.1
  · exact ⟨_,s.open_channel,Rails.graph_channel hf hq ⟨h₁,hv⟩,N.mono subset_union_left⟩

theorem Propagates.lower (h : Propagates N) (hs : s.Guarded)
    (he : ∀ x, (a,x,s.k x) ∈ N.localRegion (N.alg (s.channel ∪ s.lower))) :
    N.alg (region s.g) ≤ N.alg (s.channel ∪ s.lower) := by
  obtain ⟨f,hf⟩ := hs.exists_slice
  refine le_trans (h f _ _ (isOpen_region _) (N.isOpen_localRegion _) ?_) (N.localRegion_le _)
  intro p hp q hq hn
  have hv := Rails.above_of_causal hf hq hp hn
  rcases lt_trichotomy q.1 a with h₁ | h₁ | h₁
  · exact ⟨_,s.open_channel,Rails.graph_channel hf hq ⟨hv,h₁⟩,N.mono subset_union_left⟩
  · simpa only [← Rails.graph_at_lower hf hq h₁] using he q.2.1
  · exact ⟨_,s.open_lower,Rails.graph_lower hf hq h₁,N.mono subset_union_right⟩

theorem Propagates.rejoin (h : Propagates S.net) (D : CutData S)
    (he : ∀ s : Rails a L, s.Guarded →
      ∀ x, (0,x,s.g x) ∈ S.net.localRegion (S.net.alg (s.channel ∪ s.upper)))
    {i j : Rails.GuardedPair a L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant :=
  guarded_rejoin D (fun s hs => h.upper hs (he s hs)) hij

end UniqueCFT.Entropy.Pulse
end
