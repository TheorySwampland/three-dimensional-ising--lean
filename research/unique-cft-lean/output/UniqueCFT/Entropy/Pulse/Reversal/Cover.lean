module

public import UniqueCFT.Entropy.Pulse.Reversal.Extension
public import UniqueCFT.Entropy.Pulse.TiltLocal

/-! The exterior aperture follows from ordinary planar input, duality
of the selected disk and the null-plane wedge reconstruction. -/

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

variable {S : System H}

theorem PanelRepair.of_split (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net)) :
    PanelRepair S.net := by
  intro a L b c r U T
  exact repair_panel D hp hh hsp

theorem Speed.disk_seam_of_split (s : Speed R h τ k) (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hc : CircleCover (planeNet S.net) R) (u : Frames S.net Ω h τ k)
    (hcy : ∀ U, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω)
    (hcuts : Cuts Ω (fun p => S.net.alg (pathArm R h τ k false p)) (S.net.alg (disk R))
      (fun q => S.net.alg (pathArm R h τ k true q)) u.op)
    (hdual : (S.net.alg (disk R)).commutant ≤ planeNet S.net {z | R < ‖z‖})
    (V : RailMotion S.net Ω R) (J : Reflection S.net Ω) : DiskSeam u R :=
  s.disk_seam_of_cuts hp hc u D.locality hcy hcuts hdual V J (PanelRepair.of_split D hp hh hsp)

end UniqueCFT.Entropy.Pulse
end
