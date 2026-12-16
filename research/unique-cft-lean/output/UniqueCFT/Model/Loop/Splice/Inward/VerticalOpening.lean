module

public import UniqueCFT.Model.Loop.Splice.Inward.VerticalDual
public import UniqueCFT.Model.Loop.Splice.VerticalExact
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalValid
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRegions
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightFill
import Mathlib.Tactic.Linarith

/-! The secondary tangent stations open the tight chamber. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Curve Narrow Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {m : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν m a μ}
    {hR : IsWightmanReconstruction μ R} {q : ℝ}

theorem Vertical.gate_opening {p : Track} {B U V : Set ℂ} (h : Vertical p B U V)
    (hf : FixedArmLimit hμ hR α t) (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024)
    (hwhole : closure (U ∪ B ∪ V) = closure (interior U ∪ interior B ∪ interior V))
    (he : ExactUnions (planeNet (completedGround hμ hR).net)
      (interior B) (interior U) (interior V)) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (h.line q hq) :=
  h.gate_opening_of_region hf hq hl (h.valid hq hl hs) (h.regions hq hl hs)
    (Vertical.rim_cover p q) ⟨Vertical.room_open p q,Vertical.room_bounded p hq hs,
      Vertical.room_cover p hq hs⟩ (Vertical.core_cover p (half_pos hq)
        (by linarith only [hq,hs])) hwhole he

theorem vertical_opening (p : Track) (hf : FixedArmLimit hμ hR α t)
    (hq : 0 < q) (hl : p.ρ/4096 ≤ q) (hs : q ≤ p.ρ/1024) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (p.tight_vertical.line q hq) :=
  p.tight_vertical.gate_opening hf hq hl hs p.tight_trial_closure (hf.core_corners p)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
