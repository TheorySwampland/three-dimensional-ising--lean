module

public import UniqueCFT.Model.Loop.RecordLower
public import UniqueCFT.Model.Loop.MixedDelete
public import UniqueCFT.Lattice.Curve.PinBound

/-! Removing a distant part of the conditioning record costs only
the uniformly bounded, pinned lattice information of two separated
endpoints. The sole upper estimate concerns a pure magnetic record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P L A Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem mixedExact_shrink_of_upper (hw : Curve.Windows P A Y) (hl : IsOpen L)
    (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P)) (cl : CurveCover (frontier L))
    (hi : L ⊆ P) (hg : Disjoint (closure A) (closure (P \ closure L)))
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P)
    (hu : Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) L ∅) :
    Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L := by
  have hW : Curve.Windows L (P \ closure L) A :=
    ⟨hl,hw.base.sdiff isClosed_closure,hw.left,hw.base_bound.subset hi,
      hw.base_bound.subset sdiff_subset,hw.left_bound,
      disjoint_left.mpr (fun _ hx hy => hy.2 (subset_closure hx)),
      hw.base_left.mono_left hi,hw.base_left.mono_left sdiff_subset⟩
  have hf := Curve.pin_finite ν (Real.tendsto_exp_atTop.comp h.late) hW hg.symm
    (h.record_lower hW cl hu)
  exact GNS.mixedExact_shrink hμ hR hw.left hw.base hl ca cp cl hw.base_left.symm hi
    hw.base_bound he hf

end UniqueCFT.FixedArmLimit
end
