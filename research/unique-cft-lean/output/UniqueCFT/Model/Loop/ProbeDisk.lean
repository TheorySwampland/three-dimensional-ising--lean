module

public import UniqueCFT.Model.Loop.ProbeContact
public import UniqueCFT.Model.Loop.BentContact

/-! The rotating cap probe is recovered by applying the unit-disk
comparison to its two swung windows. Pulling both windows back in
one rigid frame returns the original lattice and net contacts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Collar.Probe
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem probe_disk (h : FixedArmLimit hμ hR α t) (ht : GNS.UnitAcross hμ hR t) :
    ProbeContact hμ hR t := by
  intro b δ ℓ g hl
  obtain ⟨U,V,e,_,he⟩ := h.exists_probe_envelope g hl
  obtain ⟨ρ,hρ,ha⟩ := e.across
  have hf := ht g.sector_frame hρ ha e.turned e.turned_left e.turned_right he
  have hx := hf.frame (planeEntropy_translation ν) (fun _ => exp_pos _)
    (GNS.vacuum_information R).unit (GNS.completed_rigid hμ hR) e.turned (swivel b) 0
  rw [Curve.frame_disk,map_zero,swung_frame,swung_frame] at hx
  exact ⟨U,V,e,hx⟩

end UniqueCFT.FixedArmLimit
end
