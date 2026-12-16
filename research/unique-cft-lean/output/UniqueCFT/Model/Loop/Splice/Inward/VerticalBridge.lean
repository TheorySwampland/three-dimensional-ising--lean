module

public import UniqueCFT.Model.Loop.Splice.Inward.VerticalTrial
public import UniqueCFT.Model.Loop.Splice.Inward.VerticalOpening

/-! The reversed second cut uses the actual tight wings of the
original trial. The contact radii are taken in a full-measure set
after the two vertical stations have been fixed geometrically. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set MeasureTheory Curve GNS.Spectrum Geometry.Collar.Band
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {a t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν n a μ}
    {hR : IsWightmanReconstruction μ R} (p : Track)

theorem regular_tight (h : FixedArmLimit hμ hR α t) (allowed : ℝ → Prop)
    (ha : ∀ᵐ q ∂volume.restrict (Ioi (0:ℝ)), allowed q) :
    RegularBridge allowed (Gate.Admitted (Pulse.planeNet (completedGround hμ hR).net)
      (GNS.diagonal hμ hR)) p.core (p.tight false) (p.tight true) := by
  apply Vertical.trial p h allowed ha
  · intro q hq
    rw [Vertical.family_eq p hq]
    exact p.tight_vertical.flex_valid (Vertical.positive hq) (Vertical.lower hq)
      (Vertical.upper hq) (Vertical.thresholds p hq)
  · intro q hq
    rw [Vertical.family_eq p hq]
    exact p.tight_vertical.flex_regions (Vertical.positive hq) (Vertical.lower hq)
      (Vertical.upper hq) (Vertical.thresholds p hq)
  intro q hq
  exact p.vertical_opening h (Vertical.positive hq) (Vertical.lower hq) (Vertical.upper hq)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
