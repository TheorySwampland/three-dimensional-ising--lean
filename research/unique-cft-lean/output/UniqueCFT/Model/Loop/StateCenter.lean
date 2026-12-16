module

public import UniqueCFT.Model.Loop.GateOpening
public import UniqueCFT.Model.Loop.StateMask

/-! The state with no lateral region handles every initial record
at the central component. Both covers are positively separated from
that component, so the unwanted classical readings can be discarded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Sweep.Curve.LineCut
open Entropy.Pulse GNS.Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {g : Gate} {C : Bool → Set ℂ}

theorem Entropy.Sweep.Curve.LineCut.StateFull.center
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D : Set ℂ → VonNeumannAlgebra H} (h : StateFull M D g C) (v : CoverChoice) :
    MixedExact M D g.joint (v.region C \ closure g.joint) := by
  have ht := h ⟨true,.empty,.empty⟩ (.inl rfl) v
  change MixedExact M D (g.joint ∪ ∅ ∪ ∅) (v.region C \ closure (g.joint ∪ ∅ ∪ ∅)) at ht
  simpa only [union_empty] using ht

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h in
theorem state_center (hw : g.Bounded) (hc : g.Covering C)
    (hf : StateFull (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) g C) :
    Exact (planeNet (completedGround hμ hR).net) g.joint ∧
      GNS.exactRecorded hμ hR g.joint (g.mark false) ∧
      GNS.exactRecorded hμ hR g.joint g.marks := by
  have hj := hf.center .none
  rw [CoverChoice.region,empty_sdiff,MixedExact,union_empty,
    GNS.join_diagonal_empty,GNS.join_diagonal_empty] at hj
  have hd (i : Bool) : Disjoint (closure g.joint) (closure (C i)) :=
    (hc.apart i).symm.mono_left (closure_mono subset_union_left)
  have hl (i : Bool) := (hd i).mono subset_closure
    ((hc.record i).trans subset_closure)
  have hr : Disjoint (closure g.joint) (closure (C false ∪ C true)) := by
    rw [closure_union]
    exact disjoint_union_right.mpr ⟨hd false,hd true⟩
  exact ⟨hj,h.mask_record hw.joint (hc.region false) (hw.mark false) (hl false) (hc.record false)
    ((hd false).mono_right (closure_mono sdiff_subset)) (hf.center .first),
    h.mask_record hw.joint ((hc.region false).union (hc.region true)) hw.marks
      (disjoint_union_right.mpr ⟨hl false,hl true⟩) (union_subset_union (hc.record false)
        (hc.record true)) (hr.mono_right (closure_mono sdiff_subset)) (hf.center .both)⟩

end FixedArmLimit
end UniqueCFT
end
