module

public import UniqueCFT.Model.Loop.StateCenter
public import UniqueCFT.Model.Loop.StateDual
public import UniqueCFT.Model.Loop.StateJump

/-! Simultaneously selecting the two guard neighborhoods. The same
parameter works for all measured states of a line cut, including the
states used only during the return of the guard records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Sweep.Curve.LineCut
open Entropy.Pulse GNS.Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α l r : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {q : LineCut} {C : Bool → Set ℂ}
    {P : ℝ → LineCut} {f : ℝ → ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem admit_of_state (hv : q.Valid) (hs : CurveCover q.gate.seam)
    (hr : q.gate.Regions) (hc : ∀ i, Region (C i)) (hp : q.Protect C)
    (hf : StateFull (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (q.gateWith C).inner C)
    (he : GateOpening (planeNet (completedGround hμ hR).net) q) :
    Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (q.gateWith C) q.B q.U q.V := by
  have hg := (hv.cutsWith hp).inner
  have hw := he.bounded hv hr hp
  have hΓ := (hv.regionsWith hp hr).boundary hs
  have hk := Protect.covering hv hp (fun i => (hc i).isOpen) hr
  obtain ⟨h₁,h₂,h₃⟩ := h.state_center hw hk hf
  obtain ⟨hF,hC,hG⟩ := h.state_dual hg hΓ hw hk hf
  exact ⟨⟨he.group,he.earlier,h₁,h₂,h.first_near hg hΓ hw (hF false),h₃⟩,
    hF,hC,hG,he.cover C⟩

variable (hlr : l < r) (hf : ∀ u ∈ Icc l r, 0 < f u)
    (hv : ∀ u ∈ Icc l r, (P u).Valid)
    (hg : ∀ u ∈ Icc l r, (P u).gate.Regions)
    (hm : ∀ s : State, s.Fits → ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      ∀ z ∈ closure (s.area (P x).gate.inner),
        (f x / f y) • z ∈ interior (closure (s.area (P y).gate.inner)))

include hlr hf hv hg hm

theorem countable_admitted :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ u ∈ Ioo l r, u ∉ Z →
      CurveCover (P u).gate.seam → GateOpening (planeNet (completedGround hμ hR).net) (P u) →
      ∃ C, (∀ i, Region (C i)) ∧ (P u).Protect C ∧
        Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
          ((P u).gateWith C) (P u).B (P u).U (P u).V := by
  obtain ⟨_,hs⟩ := h.scale
  refine ⟨_,GNS.countable_state hμ hR hs hlr hf hv hg hm,?_⟩
  intro u hu hn hΓ he
  obtain ⟨C,hc,hp,hk⟩ := not_not.mp (fun ha => hn ⟨hu,ha⟩)
  have hu' := Ioo_subset_Icc_self hu
  exact ⟨C,hc,hp,h.admit_of_state (hv u hu') hΓ (hg u hu') hc hp hk he⟩

theorem regular_of_line {allowed : ℝ → Prop} :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ u ∈ Ioo l r, u ∉ Z →
      CurveCover (P u).gate.seam → GateOpening (planeNet (completedGround hμ hR).net) (P u) →
      (∀ k < (P u).gate.count, RegularBridge allowed
        (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
        ((P u).gate.base k) ((P u).gate.piece false k) ((P u).gate.piece true k)) →
      RegularBridge allowed
        (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
        (P u).B (P u).U (P u).V := by
  obtain ⟨Z,hZ,ha⟩ := h.countable_admitted hlr hf hv hg hm
  refine ⟨Z,hZ,?_⟩
  intro u hu hn hΓ he ht
  obtain ⟨C,_,hp,had⟩ := ha u hu hn hΓ he
  have hu' := Ioo_subset_Icc_self hu
  exact (hv u hu').regularWith hΓ (hg u hu') hp had ht

end UniqueCFT.FixedArmLimit
end
