module

public import UniqueCFT.Model.Loop.RecordDelete
public import UniqueCFT.Model.Loop.MixedUpper

/-! A cut of the common magnetic record at positive distance from a
quantum endpoint leaves exact mixed duality intact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P L A Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem mixedExact_shrink (hw : Curve.Windows P A Y) (hl : IsOpen L)
    (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P)) (cl : CurveCover (frontier L))
    (hi : L ⊆ P) (hg : Disjoint (closure A) (closure (P \ closure L)))
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P) :
    Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L :=
  h.mixedExact_shrink_of_upper hw hl ca cp cl hi hg he
    (h.mixed_upper_exact hl (hw.base_bound.subset hi) cl isOpen_empty Bornology.isBounded_empty
      (by rw [frontier_empty]; exact CurveCover.empty) (disjoint_empty _)
      (GNS.mixedExact_empty hμ hR hl cl))

end UniqueCFT.FixedArmLimit
end
