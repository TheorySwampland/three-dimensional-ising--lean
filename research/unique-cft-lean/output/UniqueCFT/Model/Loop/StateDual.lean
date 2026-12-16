module

public import UniqueCFT.Model.Loop.StateGap
public import UniqueCFT.Model.Loop.StateRegion

/-! Recover the actual records used at all three stages from the
three larger covering choices. The separations are consequences of
the cut geometry and do not enter as extra duality assumptions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Narrow Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open Entropy.Sweep.Curve.LineCut
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) {g : Gate} {C : Bool → Set ℂ}
    (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded) (hc : g.Covering C)
    (hf : StateFull (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) g C)

include h hg hs hw hc hf

theorem state_record {s : State} {r : Record} (hfit : s.Fits) (ha : r.accepts s) :
    MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (s.area g) (r.layer g) :=
  h.mask_record (s.region hw) (r.choice_region hc) (r.piece_region hw)
    (Record.clear ha hg) (r.within hc) (Record.gap hg hs hw hc hfit ha) (hf s hfit r.choice)

theorem state_far (i : Bool) :
    g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i := by
  cases i <;> constructor
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨false,.far,.empty⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.near,.empty⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.near,.near⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨false,.empty,.far⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.near⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.near⟩) (r := .both) (by decide) (by decide)

theorem state_cut (i : Bool) :
    g.CutDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i := by
  cases i <;> constructor
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.empty⟩) (r := .guards) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.wing⟩) (r := .guards) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.empty⟩) (r := .partialCut) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.joined,.empty⟩) (r := .guards) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.wing⟩) (r := .partialCut) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.joined,.wing⟩) (r := .guards) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.empty⟩) (r := .partialCut) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.empty⟩) (r := .partialCut) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.rest⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.joined⟩) (r := .partialCut) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.rest⟩) (r := .both) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.rest,.joined⟩) (r := .partialCut) (by decide) (by decide)

theorem state_guard (i : Bool) :
    g.GuardDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i := by
  cases i <;> constructor
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.empty⟩) (r := .none) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.wing,.empty⟩) (r := .none) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.wing⟩) (r := .none) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.empty⟩) (r := .first) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.empty,.wing⟩) (r := .first) (by decide) (by decide)
  · simpa [State.area,Portion.area,Record.layer,Gate.priorCut,Gate.priorGuard,
      Gate.mark,Gate.marks,Gate.guards,Gate.cutOther,Gate.farOther,Gate.far,Gate.near,
      Gate.rest,union_assoc,union_left_comm,union_comm] using
      h.state_record hg hs hw hc hf (s := ⟨true,.wing,.empty⟩) (r := .first) (by decide) (by decide)

theorem state_dual :
    (∀ i, g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i) ∧
    (∀ i, g.CutDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i) ∧
    (∀ i, g.GuardDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i) :=
  ⟨h.state_far hg hs hw hc hf,h.state_cut hg hs hw hc hf,h.state_guard hg hs hw hc hf⟩

end UniqueCFT.FixedArmLimit
end
