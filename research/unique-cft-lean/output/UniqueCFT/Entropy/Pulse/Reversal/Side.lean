module

public import UniqueCFT.Entropy.Pulse.Reversal.Mirror
public import UniqueCFT.Entropy.Pulse.Reversal.ExtensionPath
public import UniqueCFT.Entropy.Pulse.TubeExterior
import Mathlib.Tactic.Linarith

/-! Return the common part of the arms to either endpoint frame.
The two-sided repair of a single pair of rails then suffices for
both orientations of the disk exterior. -/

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

variable {p : Point} {T : VonNeumannAlgebra H}

def seamSide (N : Net H) (R h τ k : ℝ) (side : Bool) (w : Path) :=
  join (N.alg (outwardTube R h τ k side w)).commutant (N.alg (outward R h τ k side w))

theorem Speed.common_le_right (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (w : Path) :
    commonArm N R h τ k w ≤ seamSide N R h τ k true w := by
  rw [commonArm, ← s.tube_join hp hc, seamSide]
  exact join_mono le_rfl (N.mono inter_subset_left)

theorem Speed.common_le_left (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k) (w : Path) :
    commonArm N R h τ k w ≤ conjugate (u.op w) (seamSide N R h τ k false w.reverse) := by
  rw [commonArm, ← s.tube_join hp hc, seamSide,conjugate_join,← conjugate_commutant,
    u.image w _ (show IsOpen (outwardTube R h τ k false w.reverse) from
      open_sweptTube _ _ _ (continuous_pathBend _ _ _ _) (continuous_pathDrift _ _ _ _)),
    s.tube_image w,u.image _ _ (outward_open _ _ _ _ _ _)]
  exact join_mono le_rfl (N.mono inter_subset_right)

theorem Frames.local_return (u : Frames N Ω h τ k) (w : Path)
    (h : transport h τ k w p ∈ N.localRegion (conjugate (u.op w) T)) :
    p ∈ N.localRegion T := by
  obtain ⟨U,ho,hp,he⟩ := h
  have hm : IsOpen (transport h τ k w ⁻¹' U) := ho.preimage (pathFrame h τ k true w).continuous
  refine ⟨_,hm,hp,?_⟩
  have hv : conjugate (u.op w) (N.alg (transport h τ k w ⁻¹' U)) ≤ conjugate (u.op w) T := by
    rw [u.image w _ hm]
    exact (N.mono (image_preimage_subset _ _)).trans he
  simpa only [conjugate_inv] using conjugate_le.mp hv

theorem Speed.left_seam (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N)
    (hw : Path.Straight w) (ha : a ∈ Ioo 0 (duration h w.reverse))
    {y : ℝ} (hy : y = R ∨ y = -R) :
    sweepPoint R h τ k false w.reverse a y ∈ N.localRegion (seamSide N R h τ k false w.reverse) := by
  rw [duration_reverse] at ha
  have ht : duration h w-a ∈ Ioo 0 (duration h w) :=
    ⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩
  apply u.local_return w
  rw [← pathFrame_right,reverse_edge_point w hy.symm]
  obtain ⟨U,ho,hx,hU⟩ := s.common_seam hl hr V J hw ht hy
  exact ⟨U,ho,hx,hU.trans (s.common_le_left hp hc u w)⟩

theorem Speed.lateral_seam (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N)
    (side : Bool) (w : Path) (hw : Path.Straight w)
    (a : ℝ) (ha : a ∈ Ioo 0 (duration h w)) (y : ℝ) (hy : y = R ∨ y = -R) :
    sweepPoint R h τ k side w a y ∈ N.localRegion (seamSide N R h τ k side w) := by
  cases side
  · have ha' : a ∈ Ioo 0 (duration h w.reverse.reverse) := by simpa using ha
    simpa only [List.reverse_reverse] using s.left_seam hp hc u hl V J hr hw.reverse ha' hy
  obtain ⟨U,ho,hx,hU⟩ := s.common_seam hl hr V J hw ha hy
  exact ⟨U,ho,hx,hU.trans (s.common_le_right hp hc w)⟩

theorem Speed.exterior_le (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N)
    (side : Bool) (w : Path) (hw : Path.Straight w) :
    planeNet N {z | R < ‖z‖} ≤ seamSide N R h τ k side w :=
  s.outward_exterior hp hc hl u side w hw (s.lateral_seam hp hc u hl V J hr side w hw)

end UniqueCFT.Entropy.Pulse
end
