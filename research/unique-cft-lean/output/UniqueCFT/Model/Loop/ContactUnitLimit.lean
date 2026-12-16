module

public import UniqueCFT.Model.Loop.ContactDilation
public import UniqueCFT.Lattice.Loop.ContactShift

/-! Return the common unit contact limits to the joint law of physical
labels. The good radii are those of the original extraction, sampled
at every positive rational perturbation before undoing the mesh shift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Real Set Entropy Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation Entropy.Pulse GNS.Spectrum
open Selection Selection.AngularProbe
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t u : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P : AngularProfile}
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : AngularProbe P Ξ}

theorem Entropy.Sweep.Inner.Saturation.AtRadius.shift_scale {d r : ℝ} {q : ℝ → ℝ → ℝ}
    (h : AtRadius ν t q (d*r)) (hd : 0 < d) :
    AtRadius ν (fun i => t i + log d) q r := by
  constructor
  · intro x hx
    simpa only [exp_add,exp_log hd,mul_assoc] using h.excess x hx
  intro x y hx hy
  simpa only [exp_add,exp_log hd,mul_assoc] using h.contact x y hx hy

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem contact_cuts_of_unit (hl : Q.localRadii) (he : GNS.UnitContactCuts hμ hR α)
    (hr : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t (GNS.unitContact hμ hR) r) :
    Q.contactCuts hμ hR t := by
  obtain ⟨Z,hZ,hq⟩ := he t h hr
  obtain ⟨_,hs⟩ := h.scale
  filter_upwards [hl.ae_width hZ,hl.ae_rational hr] with z hz hw
  have hd := add_pos (inner_pos 0 z) (cap_pos 0 z)
  have ht := hq (relativeWidth z) ⟨width_lower z,hz.1.2⟩ hz.2.1 _ hd
    (fun a ha => (hw a ha).shift_scale hd)
  exact ht.from_unit (GNS.vacuum_information R).unit
    (GNS.reconstructed_scale hμ hR hs _ (inv_pos.mpr hd)) hd hz.1

theorem contact_difference_of_unit (k : FixedArmLimit hμ hR α u)
    (hl : Q.localRadii) (hα : 0 < α) (d : LoopData P (planeEntropy ν) (log 2))
    (he : GNS.UnitContactCuts hμ hR α) :
    Tendsto (fun n => (Q.column d (t n)).contact - (Q.column d (u n)).contact) atTop (𝓝 0) :=
  h.contact_difference_of_cuts k hl hα d fun _ hv => hv.contact_cuts_of_unit hl he

end FixedArmLimit
end UniqueCFT
end
