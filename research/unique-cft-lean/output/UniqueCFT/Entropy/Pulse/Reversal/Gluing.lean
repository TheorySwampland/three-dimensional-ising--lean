module

public import UniqueCFT.Entropy.Pulse.Reversal.Join
public import UniqueCFT.Entropy.Pulse.Tube

/-! Physical gluing at all three cuts of a pulse word. The same
motion implements the arm and tube results at each cut. -/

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

theorem Speed.gluing (s : Speed R h τ k) (hp : Propagates N)
    (hc : CircleCover (planeNet N) R) (u : Frames N Ω h τ k) :
    Gluing N R h τ k :=
  ⟨s.glue_right hp hc u,s.glue_left hp hc u,s.glue_tube hp hc u⟩

end UniqueCFT.Entropy.Pulse
end
