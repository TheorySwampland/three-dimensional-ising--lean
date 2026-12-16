module

public import UniqueCFT.Model.Loop.Fixed
import Mathlib.Tactic.Ring

/-! At a fixed tangent the recovered finite contacts bound the
original extended charge before taking real parts. This rules out
a hidden infinite value of the transformed disk contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem contact_bound (h : FixedArmLimit hμ hR α t) (hα : 0 < α) :
    ContactBound (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1
      (physicalStrip μ 1 / 2) := by
  obtain ⟨φ,hφ,he⟩ := h.extract hα
  have ht := h.late.comp hφ.tendsto_atTop
  have hl := ((isSubsequentialScalingLimit_iff_magneticOrbit h.late).mp h.field).comp
    hφ.tendsto_atTop
  have hf := (isSubsequentialScalingLimit_iff_magneticOrbit ht).mpr hl
  have hN := tendsto_exp_atTop.comp ht
  have hw := (GNS.physical_window_trials hμ hR hf hN
    (Eventually.of_forall fun j => exp_neg ((t ∘ φ) j))).2
  rw [← GNS.reconstructed_plane hμ hR] at hw
  have hv := (GNS.vacuum_information R).unit
  have hd := hw.finite ν hv hN
  have hm := GNS.completed_local hμ hR
  obtain ⟨s,ha,hb⟩ := (Selection.ae_exp_iff.mpr
    (he.and (ae_restrict_of_ae (hd.ae_regular hv hm.isotone)))).exists
  let r := exp s
  have hr : 0 < r := exp_pos s
  have hn := hw.net hv hd hm (GNS.completed_cover hμ hR r) hb hr
    (s := fun _ => r) tendsto_const_nhds
  obtain ⟨_,hs⟩ := h.scale
  intro u v hu hv'
  have hx := hn.le_contactLimit ν hv hr (mul_pos hr hu) (mul_pos hr hv')
    tendsto_const_nhds hN
  have hy := (GNS.reconstructed_scale hμ hR hs r hr).cut_scale hv hr 1 u v
  rw [mul_one] at hy
  rw [hy] at hx
  have hz : Tendsto (scaledContact (planeEntropy ν) (exp ∘ t ∘ φ)
      (fun _ => r) (r*u) (r*v)) atTop (𝓝 (GNS.unitContact hμ hR v u)) := by
    apply (ha.contact v u hv' hu).congr
    intro j
    simp only [scaledContact,Function.comp_apply,r]
    congr 1 <;> ring
  rw [contactLimit,(ENNReal.tendsto_ofReal hz).liminf_eq] at hx
  exact hx.trans (ENNReal.ofReal_le_ofReal (by
    rw [min_comm]; exact h.law.bound _ _ hv'.le hu.le))

end UniqueCFT.FixedArmLimit
end
