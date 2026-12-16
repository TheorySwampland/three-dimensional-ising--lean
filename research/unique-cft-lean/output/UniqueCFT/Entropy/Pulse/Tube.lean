module

public import UniqueCFT.Entropy.Pulse.TubeFrame
public import UniqueCFT.Entropy.Pulse.TubeJoin
public import UniqueCFT.Entropy.Pulse.Gluing

/-! The two endpoint decompositions of an arbitrary pulse tube agree.
The statement uses ordinary covariance, disk additivity and propagation
on strictly spacelike graphs, with no algebraic assumption on the seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ}

theorem Speed.tube_join (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (side : Bool) (w : Path) :
    N.alg (outwardTube R h τ k side w) =
      join (N.alg (disk R)) (N.alg (outward R h τ k side w)) := by
  obtain ⟨hb₀,hc₀⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  have ha : Advances R (duration h w) (pathBend h τ k w) :=
    advances_of_bound (abs_nonneg k) ((mul_comm _ _).trans_lt s.subluminal)
      (fun x y => pathBend_sub_le k w x y s.step s.shoulder s.short) hb₀
  obtain ⟨_,hf⟩ := s.sweep_graph side w
  have hL := duration_nonneg s.step.le w
  obtain ⟨_,hg⟩ := TubeGraph.extend hL hb₀ hc₀ ha hf
  exact join_of_tubeGraph hp hc hg s.radius hL (continuous_pathBend _ _ _ _)
    (continuous_pathDrift _ _ _ _) hb₀ hc₀ ha

theorem Speed.glue_tube (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k) (q : Path) :
    join (N.alg (disk R)) (N.alg (pathArm R h τ k true q)) =
      join (N.alg (transport h τ k q '' disk R))
        (N.alg (transport h τ k q '' pathArm R h τ k false q)) := by
  change join (N.alg (disk R)) (N.alg (outward R h τ k true q)) =
    join (N.alg (transport h τ k q '' disk R))
      (N.alg (transport h τ k q '' outward R h τ k false q.reverse))
  have ho : IsOpen (outwardTube R h τ k false q.reverse) :=
    open_sweptTube _ _ _ (continuous_pathBend _ _ _ _) (continuous_pathDrift _ _ _ _)
  rw [← s.tube_join hp hc, ← s.tube_image, ← u.image q _ ho,
    s.tube_join hp hc, conjugate_join, u.image _ _ (isOpen_disk _),
    u.image _ _ (outward_open _ _ _ _ _ _)]

end UniqueCFT.Entropy.Pulse
end
