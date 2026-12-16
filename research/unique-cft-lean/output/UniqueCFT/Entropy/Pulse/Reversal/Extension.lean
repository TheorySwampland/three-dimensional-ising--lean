module

public import UniqueCFT.Entropy.Pulse.Reversal.Side
public import UniqueCFT.Entropy.Pulse.Reversal.Gluing
public import UniqueCFT.Entropy.Pulse.Mount
public import UniqueCFT.Entropy.Pulse.Physical

/-! Every word is a prefix of a balanced one. The rest of that arm
joins its exterior, giving the disk aperture without any condition
on the terminal frame. -/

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

theorem Speed.adjacent_apart (s : Speed R h τ k) (hl : Local N.alg)
    (side : Bool) (w v : Path) :
    Apart (N.alg (pathFrame h τ k side w '' outward R h τ k side v))
      (N.alg (outward R h τ k side w)) := by
  apply hl _ _ (outward_open _ _ _ _ _ _)
    ((pathFrame _ _ _ _ _).isOpenMap _ (outward_open _ _ _ _ _ _))
  rintro x hx _ ⟨y,hy,rfl⟩
  have hy' : y ∈ rawArm R (duration h v) side (pathBend h τ k v) (pathDrift h τ k v) :=
    interior_subset hy
  have ht := spacelike_adjacent hy'.1
    (show x ∈ arm R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w) from hx)
  obtain ⟨hb,hc⟩ := trajectory_end k w s.step s.shoulder s.short
  rw [hb,hc] at ht
  exact spacelike_symm ht

theorem Speed.straight_rejoin (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N)
    (hd : (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖})
    (side : Bool) (w : Path) (hw : Path.Straight w) :
    ∃ T, Apart T (N.alg (outward R h τ k side w)) ∧
      join T (N.alg (outward R h τ k side w)) = (N.alg (disk R)).commutant := by
  have ht := s.tube_join hp hc side w
  refine ⟨(N.alg (outwardTube R h τ k side w)).commutant, anti ?_,
    le_antisymm (join_le.mpr ⟨anti ?_, ?_⟩) (hd.trans (s.exterior_le hp hc u hl V J hr side w hw))⟩
  · exact (le_join_right _ _).trans_eq ht.symm
  · exact (le_join_left _ _).trans_eq ht.symm
  exact Apart.symm (hl _ _ (outward_open _ _ _ _ _ _) (isOpen_disk _)
    (fun _ hx _ hy => spacelike_disk hx hy))

theorem Speed.outward_rejoin (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N)
    (hd : (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖})
    (side : Bool) (w : Path) :
    ∃ T, Apart T (N.alg (outward R h τ k side w)) ∧
      join T (N.alg (outward R h τ k side w)) = (N.alg (disk R)).commutant := by
  obtain ⟨v,hv⟩ := Path.exists_straight_extension w
  obtain ⟨T,ht,he⟩ := s.straight_rejoin hp hc u hl V J hr hd side _ hv
  obtain ⟨m,hm⟩ := u.side_frame side w
  rw [s.glue_outward hp hc side w v m hm] at ht he
  refine ⟨join T (N.alg (pathFrame h τ k side w '' outward R h τ k side v)),
    (ht.mono le_rfl (le_join_left _ _)).join_left (s.adjacent_apart hl side w v),?_⟩
  rw [join_assoc, join_comm (N.alg (pathFrame h τ k side w '' outward R h τ k side v)),he]

theorem Speed.disk_seam_of_cuts (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (hl : Local N.alg) (hcy : ∀ U, IsOpen U → U.Nonempty → Cyclic (N.alg U) Ω)
    (hcuts : Cuts Ω (fun p => N.alg (pathArm R h τ k false p)) (N.alg (disk R))
      (fun q => N.alg (pathArm R h τ k true q)) u.op)
    (hdual : (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖})
    (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N) : DiskSeam u R where
  cuts := hcuts
  disk := hcy _ (isOpen_disk _) (disk_nonempty s.radius)
  cyclic _ _ := hcy _ (isOpen_pathArm _ _ _ _ _ _)
  rejoin i w _ := s.outward_rejoin hp hc u hl V J hr hdual i (if i then w else w.reverse)

theorem Speed.disk_seam [TopologicalSpace.SeparableSpace H] (s : Speed R h τ k)
    (hp : Propagates N) (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k)
    (d : LocalData N Ω)
    (hdual : (N.alg (disk R)).commutant ≤ planeNet N {z | R < ‖z‖})
    (V : RailMotion N Ω R) (J : Reflection N Ω) (hr : PanelRepair N) : DiskSeam u R :=
  s.disk_seam_of_cuts hp hc u d.locality d.cyclic (d.cuts s (s.gluing hp hc u) u) hdual V J hr

end UniqueCFT.Entropy.Pulse
end
