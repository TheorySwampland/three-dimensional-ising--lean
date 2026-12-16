module

public import UniqueCFT.Entropy.Pulse.Tube
public import UniqueCFT.Entropy.Pulse.Reversal.Join
public import UniqueCFT.Geometry.Pulse.TubeOutside

/-! Exterior localization for one arm. The only seam information
required is local coverage at the open intervals on the two lateral
edges. The initial rim is spacelike to the exterior, and the final
one can be removed in its own frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Set Metric
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ}

theorem Speed.tube_graph (s : Speed R h τ k) (side : Bool) (w : Path) :
    ∃ f : Slice, TubeGraph f R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w) := by
  obtain ⟨hb₀,hc₀⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  have ha : Advances R (duration h w) (pathBend h τ k w) :=
    advances_of_bound (abs_nonneg k) ((mul_comm _ _).trans_lt s.subluminal)
      (fun x y => pathBend_sub_le k w x y s.step s.shoulder s.short) hb₀
  obtain ⟨_,hf⟩ := s.sweep_graph side w
  exact TubeGraph.extend (duration_nonneg s.step.le w) hb₀ hc₀ ha hf

private theorem exterior_clear {p q : Point} (hp : p ∈ develop {z : ℂ | R < ‖z‖})
    (hn : ¬spacelike p q) : q ∉ disk R ∧ q ∉ plane '' sphere 0 R := by
  constructor
  · intro h
    rw [← develop_ball] at h
    refine hn (spacelike_develop ?_ hp h)
    exact disjoint_left.mpr fun z hz h' => (mem_ball_zero_iff.mp h').not_gt hz
  · rintro ⟨z,hz,rfl⟩
    have h : R < ‖z‖ := hp (mem_shadow.mpr hn)
    exact h.ne (mem_sphere_zero_iff_norm.mp hz).symm

theorem Frames.side_frame (u : Frames N Ω h τ k) (side : Bool) (w : Path) :
    ∃ v : Motion H, ∀ U, IsOpen U →
      conjugate v (N.alg U) = N.alg (pathFrame h τ k side w '' U) := by
  cases side
  · exact ⟨(u.op w.reverse)⁻¹, fun U ho => by
      simpa only [List.reverse_reverse] using u.reverse_image w.reverse U ho⟩
  exact ⟨u.op w, u.image w⟩

theorem Speed.outward_exterior_of_seams (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (hl : Local N.alg) (u : Frames N Ω h τ k)
    (side : Bool) (w : Path)
    (hs : ∀ a ∈ Ioo 0 (duration h w), ∀ y : ℝ, y = R ∨ y = -R →
      sweepPoint R h τ k side w a y ∈ N.localRegion
        (join (N.alg (outwardTube R h τ k side w)).commutant
          (N.alg (outward R h τ k side w)))) :
    planeNet N {z : ℂ | R < ‖z‖} ≤ join (N.alg (outwardTube R h τ k side w)).commutant
      (N.alg (outward R h τ k side w)) := by
  have ho : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hU := isOpen_develop ho
  have hL := duration_nonneg s.step.le w
  have hb := continuous_pathBend h τ k w
  have hd := continuous_pathDrift h τ k w
  obtain ⟨hb₀,hc₀⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  obtain ⟨f,hf⟩ := s.tube_graph side w
  obtain ⟨v,hv⟩ := u.side_frame side w
  rw [planeNet_open N ho]
  refine propagate_moved_circle hp hc f (pathFrame h τ k side w) v hv pathFrame_plane
    hU (isOpen_causal_contact hU) (fun p hp _ _ hn => ⟨p,hp,hn⟩) ?_
  rintro q ⟨hq,p,hp',hn⟩ hend
  obtain ⟨hnot,hcircle⟩ := exterior_clear hp' hn
  rcases lt_trichotomy (tubeMargin R (duration h w) side (pathBend h τ k w) q.2) 0 with
    hneg | heq | hpos
  · obtain ⟨W,hw,hi,hspace⟩ := hf.outside_patch s.radius hL hb hb₀ hq hneg
    exact ⟨W, hw, hi, (hl _ _ (open_sweptTube _ _ _ hb hd) hw hspace).trans
      (le_join_left _ _)⟩
  · have hi : ∀ i, ∀ x ∈ Icc (-R) R, q ≠ rim R i x :=
      fun i x hx he => hcircle (he.symm ▸ rim_circle s.radius i hx)
    have ht : ∀ x ∈ Icc (-R) R, q ≠ sweepPoint R h τ k side w (duration h w) x := by
      intro x hx he
      rw [s.sweep_finish] at he
      exact hend (he.symm ▸ mem_image_of_mem _ (rim_circle s.radius side hx))
    obtain ⟨a,ha,y,hy,he⟩ := hf.side_contact s.radius hL hb hb₀ hc₀ hq heq hi ht
    rw [he]
    exact hs _ ha _ hy
  · have harm := (hf.split s.radius hL hb hd hq hpos hcircle).resolve_left hnot
    exact ⟨_,outward_open R h τ k side w,harm,le_join_right _ _⟩

theorem Speed.outward_exterior (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (hl : Local N.alg) (u : Frames N Ω h τ k)
    (side : Bool) (w : Path) (_hw : Path.Straight w)
    (hs : ∀ a ∈ Ioo 0 (duration h w), ∀ y : ℝ, y = R ∨ y = -R →
      sweepPoint R h τ k side w a y ∈ N.localRegion
        (join (N.alg (outwardTube R h τ k side w)).commutant
          (N.alg (outward R h τ k side w)))) :
    planeNet N {z : ℂ | R < ‖z‖} ≤ join (N.alg (outwardTube R h τ k side w)).commutant
      (N.alg (outward R h τ k side w)) :=
  s.outward_exterior_of_seams hp hc hl u side w hs

end UniqueCFT.Entropy.Pulse
end
