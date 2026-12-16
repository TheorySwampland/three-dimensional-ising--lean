module

public import UniqueCFT.Geometry.Pulse.CappedEdge
public import UniqueCFT.Entropy.Pulse.CappedTransfer
public import UniqueCFT.Entropy.Pulse.Tube

/-! The capped two-rail region maps into the swept tube of the word.
Combined with the two-piece Cauchy section, this identifies its local
algebra without an additional physical propagation assumption. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Geometry.Pulse Geometry.Wedge PulseWord Set
open PulseWord.Algebra (join conjugate_join)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ} {w : Path} (s : Speed R h τ k)

theorem capped_tube (hw : Path.Straight w) :
    (s.rails hw).capped ⊆ railFrame R '' outwardTube R h τ k true w := by
  intro p hp
  have hv := Rails.capped_margin hp
  obtain ⟨hb,hc⟩ := s.ends hw (a := duration h w) (fun h => (lt_irrefl _) h.2)
  refine ⟨railFrame R p,⟨tubeMargin_pos.mpr ?_,?_⟩,railFrame_twice _ _⟩
  · simp only [orient_true,hb,zero_mul,add_zero]
    rw [add_comm (width _ _) (duration _ _)]
    exact hv
  rintro _ ((⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨⟨u,a⟩,⟨hu,_⟩,rfl⟩)
  · exact Rails.capped_left s.radius hp hu
  · rw [hb,hc]
    exact Rails.capped_right s.radius hp hu
  · dsimp only
    rw [← spacelike_railFrame R, railFrame_twice]
    rcases hu with hu | hu
    · rw [show u = -R from hu,s.edge_lower]
      exact (s.rails hw).test_lower hp.1 _
    · rw [show u = R from hu,s.edge_upper]
      exact (s.rails hw).test_upper hp.1 _

theorem propagates_of_tube (V : RailMotion N Ω R) (hp : Pulse.Propagates N)
    (hc : Sweep.CircleCover (planeNet N) R) : s.Propagates N := by
  intro w hw
  have ho : IsOpen (outwardTube R h τ k true w) :=
    open_sweptTube _ _ _ (continuous_pathBend _ _ _ _) (continuous_pathDrift _ _ _ _)
  refine (N.mono (s.capped_tube hw)).trans ?_
  rw [← V.image _ ho,s.tube_join hp hc,conjugate_join,V.image _ (isOpen_disk _),
    V.image _ (outward_open _ _ _ _ _ _),alg_union _ (isOpen_railFrame _ (isOpen_disk _))
      (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))]
  exact le_rfl

theorem whole_capped (V : RailMotion N Ω R) (hp : Pulse.Propagates N)
    (hc : Sweep.CircleCover (planeNet N) R) (hw : Path.Straight w) :
    wholeTube N R h τ k w = N.alg (s.rails hw).capped := by
  refine le_antisymm (s.whole_le_capped N hw) ?_
  have hv := s.propagates_of_tube V hp hc hw
  rw [alg_union _ (isOpen_railFrame _ (isOpen_disk _))
    (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))] at hv
  exact hv

end UniqueCFT.Entropy.Pulse.Speed
end
