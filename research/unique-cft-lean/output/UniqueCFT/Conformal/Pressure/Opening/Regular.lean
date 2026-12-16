module

public import UniqueCFT.Conformal.Pressure.Opening.Select
public import UniqueCFT.Conformal.Pressure.Opening.Cost
public import UniqueCFT.Conformal.Pressure.Opening.Closed
public import UniqueCFT.Conformal.Pressure.ThinAffine
import Mathlib.Tactic.Linarith

/-! One pair of good boxes for every placement of a marked change.
The width selection depends on the physical plane alone. In particular
the same inner box can be removed from both copies of the segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.ThinPlane

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set
open PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G} {u : ℝ}

theorem regular (p : ThinPlane G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hc : IsolatedCost G.vacuum (planeNet G.net)) (hu : 0 < u) :
    ∃ w ∈ Ioo u (2*u), ∃ W ∈ Ioo (64*u) (128*u),
      G.net.alg (develop (Geometry.Pulse.Short.box w)) = Aperture.piece G.net w 0 ∧
      ClosedOver (G.net.alg (develop (Geometry.Pulse.Short.box W \
        closure (Geometry.Pulse.Short.box w)))) (Aperture.piece G.net w 0) ∧
      ∀ {g : Profile}, AffineRemote (128*u) g →
        chargeAt G.vacuum (G.net.alg (opposite g))
          (G.net.alg (develop (Geometry.Pulse.Short.box W))).commutant
          (Aperture.piece G.net w 0) ≠ ⊤ := by
  obtain ⟨w,hw,W,hW,h₁,h₂⟩ := regular_boxes p.outer D.covariant hu
  have hv := hu.trans hw.1
  have hlt : w < W := by linarith only [hw.2,hu,hW.1]
  have he := box_piece G hh hv h₁
  refine ⟨w,hw,W,hW,he,?_,fun {_} hg => ?_⟩
  · rw [← he]
    exact box_closed_over G hh hr hv hlt h₂
  · rw [← he]
    exact Pressure.Budget.affine_finite D v hc hv (by linarith only [hw.2,hW.1]) hW.2.le hg

end UniqueCFT.Entropy.Pulse.ThinPlane
end
