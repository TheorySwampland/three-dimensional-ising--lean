module

public import UniqueCFT.Model.Loop.StateJump
public import UniqueCFT.Model.Loop.MarkedCenter

/-! Simultaneous choices for the reverse gates. The dilation center
stays fixed while the aperture, relative scale, and two guards vary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve
open Entropy.Sweep.Curve.LineCut Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {P : ℝ → LineCut} {f : ℝ → ℝ} {l r : ℝ}
    {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {Δ : ℝ}

theorem countable_state_center (hs : IsScaleCovariant μ Δ) (c : ℂ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (hv : ∀ t ∈ Icc l r, (P t).Valid)
    (hg : ∀ t ∈ Icc l r, (P t).gate.Regions)
    (hm : ∀ s : State, s.Fits → ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      ∀ z ∈ closure (s.area (P x).gate.inner),
        (f x / f y) • (z-c)+c ∈ interior (closure (s.area (P y).gate.inner))) :
    {t ∈ Ioo l r | ¬ ∃ C, (∀ i, Region (C i)) ∧ (P t).Protect C ∧
      StateFull (planeNet (completedGround hμ hR).net) (diagonal hμ hR)
        ((P t).gateWith C).inner C}.Countable := by
  obtain ⟨F,hF,hR',hP⟩ := exists_protection_center
  let W (t : ℝ) (C : Bool → Set ℂ) (i : Bool) := (fun z => f t • (z-c)+c) ⁻¹' C i
  apply select_state (W := W) hF
  · intro t ht
    obtain ⟨C,hC,hc⟩ := hP (P t) (hv t ht) c _ (hf t ht)
    exact ⟨C,hC,fun i => ⟨(hR' C hC i).isOpen.preimage (by fun_prop),
      hc.bounded i,hc.curve i⟩,hc⟩
  intro C hC s ha v
  have he (t) : v.region (W t C) = (fun z => f t • (z-c)+c) ⁻¹' v.region C := by
    cases v <;> rfl
  simp only [he]
  have hr (x) (hx : x ∈ Icc l r) := s.region ((hv x hx).bounded (hg x hx))
  exact countable_marked_center_fixed hμ hR hs c hlr hf
    (fun _ hx => (hr _ hx).isOpen) (fun _ hx => (hr _ hx).bounded)
    (fun _ hx => (hr _ hx).curve) (hm s ha) (v.regular (hR' C hC))

end UniqueCFT.GNS
end
