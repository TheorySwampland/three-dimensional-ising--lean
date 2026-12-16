module

public import UniqueCFT.Lattice.Loop.Splice.Inward.TightInset
public import UniqueCFT.Model.Loop.Outer

/-! All four trials at the inward bend have outer regular algebras.
Filling the omitted circular seams permits the same contraction on
every trial. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve Entropy.Sweep.Splice.Inward
open GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν n a μ}
    {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) (p : Track)

include h

theorem core_opened (A : Set Bool) :
    OuterRegular (planeNet (completedGround hμ hR).net) (p.opened A) :=
  GNS.outer_fill (h.outer_inset (p.solid_open A) (p.solid_bounded A) ⟨_,p.solid_hub A⟩
    (p.solid_inset A)) (p.opened_open A) (p.opened_solid A) (p.solid_seam A)

theorem core_regular :
    RegularUnions (planeNet (completedGround hμ hR).net) (interior p.core)
      (interior (p.tight false)) (interior (p.tight true)) := by
  constructor
  · simpa [Track.opened] using h.core_opened p ∅
  · simpa [Track.opened] using h.core_opened p {false}
  · simpa [Track.opened] using h.core_opened p {true}
  have hu : (⋃ i, interior (p.tight i)) =
      interior (p.tight false) ∪ interior (p.tight true) := by
    ext
    simp only [mem_iUnion,mem_union,Bool.exists_bool]
  simpa [Track.opened,union_assoc,hu] using h.core_opened p {false,true}

theorem core_corners :
    ExactUnions (planeNet (completedGround hμ hR).net) (interior p.core)
      (interior (p.tight false)) (interior (p.tight true)) :=
  GNS.regular_exact (h.core_regular p)

end UniqueCFT.FixedArmLimit
end
