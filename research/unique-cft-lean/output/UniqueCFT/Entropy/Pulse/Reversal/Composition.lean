module

public import UniqueCFT.Entropy.Pulse.Reversal.Section
public import UniqueCFT.Entropy.Pulse.CircleSlice
public import UniqueCFT.Entropy.Pulse.Gluing

/-! Concatenation at an arbitrary moving circle. The forward
inclusion uses propagation with one circular seam removed. For the
opposite inclusion each subarm is propagated on its own graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

open PulseWord.Algebra
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}

theorem Speed.outward_le (s : Speed R h τ k) (hp : Propagates N)
    {U : Set Point} (ho : IsOpen U)
    (ht : ∀ a ∈ Ioo 0 (duration h w), ∀ u ∈ Ioo (-R) R,
      sweepPoint R h τ k side w a u ∈ U) :
    N.alg (outward R h τ k side w) ≤ N.alg U := by
  obtain ⟨f,hf⟩ := s.sweep_graph side w
  apply hp f _ _ (outward_open _ _ _ _ _ _) ho
  intro x hx y hy hn
  obtain ⟨a,ha,u,hu,rfl⟩ := s.exists_sweep hf hy (s.sweep_causal hf x hx y hy hn)
  exact ht a ha u hu

theorem Speed.prefix_le (s : Speed R h τ k) (hp : Propagates N)
    (side : Bool) (w v : Path) :
    N.alg (outward R h τ k side w) ≤ N.alg (outward R h τ k side (w++v)) := by
  apply s.outward_le hp (outward_open _ _ _ _ _ _)
  intro a ha u hu
  rw [← s.sweep_prefix side w v ha.2.le]
  exact s.sweep_inside ⟨ha.1,ha.2.trans_le (by
    rw [duration_append]
    exact le_add_of_nonneg_right (duration_nonneg s.step.le v))⟩ hu

theorem Speed.suffix_le (s : Speed R h τ k) (hp : Propagates N)
    (side : Bool) (w v : Path) (op : Motion H)
    (hi : ∀ U, IsOpen U → conjugate op (N.alg U) = N.alg (pathFrame h τ k side w '' U)) :
    N.alg (pathFrame h τ k side w '' outward R h τ k side v) ≤
      N.alg (outward R h τ k side (w++v)) := by
  have ho := (outward_open R h τ k side (w++v)).preimage (pathFrame h τ k side w).continuous
  have he : N.alg (outward R h τ k side v) ≤
      N.alg (pathFrame h τ k side w ⁻¹' outward R h τ k side (w++v)) := by
    apply s.outward_le hp ho
    intro a ha u hu
    rw [mem_preimage, ← s.sweep_suffix side w v ha.1.le]
    refine s.sweep_inside ⟨add_pos_of_nonneg_of_pos (duration_nonneg s.step.le w) ha.1,?_⟩ hu
    rw [duration_append]
    exact add_lt_add_right ha.2 _
  rw [← hi _ (outward_open _ _ _ _ _ _)]
  refine (conjugate_mono op he).trans ?_
  rw [hi _ ho]
  exact N.mono (image_preimage_subset _ _)

theorem Speed.glue_outward (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (side : Bool) (w v : Path) (op : Motion H)
    (hi : ∀ U, IsOpen U → conjugate op (N.alg U) = N.alg (pathFrame h τ k side w '' U)) :
    N.alg (outward R h τ k side (w++v)) =
      join (N.alg (outward R h τ k side w))
        (N.alg (pathFrame h τ k side w '' outward R h τ k side v)) := by
  refine le_antisymm ?_ (join_le.mpr ⟨s.prefix_le hp side w v,s.suffix_le hp side w v op hi⟩)
  obtain ⟨f,hf⟩ := s.sweep_graph side (w++v)
  have ho := outward_open R h τ k side (w++v)
  refine propagate_moved_circle hp hc f (pathFrame h τ k side w) op hi
    (fun z t hn => pathFrame_plane z t hn) ho ho (s.sweep_causal hf) ?_
  intro x hx hn
  obtain ⟨a,ha,u,hu,rfl⟩ := s.exists_sweep hf hx.1 hx.2
  rcases s.split_sweep ha hu hn with ht | ht
  · exact ⟨_,outward_open _ _ _ _ _ _,ht,le_join_left _ _⟩
  exact ⟨_,(pathFrame h τ k side w).isOpenMap _ (outward_open _ _ _ _ _ _),
    ht,le_join_right _ _⟩

end UniqueCFT.Entropy.Pulse
end
