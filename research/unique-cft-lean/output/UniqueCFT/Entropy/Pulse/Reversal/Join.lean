module

public import UniqueCFT.Entropy.Pulse.Reversal.Composition

/-! The two arm identities in the original resting frames.
For the left arm the cut is restored by conjugating with the
forward motion after gluing in the outward frame. -/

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

theorem Frames.reverse_image (u : Frames N Ω h τ k) (w : Path)
    (U : Set Point) (ho : IsOpen U) :
    conjugate (u.op w)⁻¹ (N.alg U) = N.alg (pathFrame h τ k false w.reverse '' U) := by
  rw [pathFrame_left]
  have hi := u.image w _ ((pathFrame h τ k true w).symm.isOpenMap _ ho)
  rw [← pathFrame_right, image_image] at hi
  simp only [Homeomorph.apply_symm_apply, image_id'] at hi
  rw [← hi, conjugate_inv]

theorem Speed.glue_right (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k) (q r : Path) :
    N.alg (pathArm R h τ k true (q ++ r)) =
      join (N.alg (pathArm R h τ k true q))
        (N.alg (transport h τ k q '' pathArm R h τ k true r)) :=
  s.glue_outward hp hc true q r (u.op q) (u.image q)

theorem Speed.glue_left (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k) (p q : Path) :
    N.alg (transport h τ k q '' pathArm R h τ k false (p ++ q)) =
      join (N.alg (transport h τ k q '' pathArm R h τ k false q))
        (N.alg (pathArm R h τ k false p)) := by
  have hq := s.glue_outward hp hc false q.reverse p.reverse (u.op q)⁻¹ (u.reverse_image q)
  rw [← u.reverse_image q _ (outward_open _ _ _ _ _ _)] at hq
  have he := congrArg (conjugate (u.op q)) hq
  rw [conjugate_join, u.image _ _ (outward_open _ _ _ _ _ _),
    u.image _ _ (outward_open _ _ _ _ _ _), ← conjugate_mul, mul_inv_cancel, conjugate_one] at he
  simpa only [pathArm, Bool.false_eq_true, ↓reduceIte, List.reverse_append, outward] using he

end UniqueCFT.Entropy.Pulse
end
