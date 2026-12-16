module

public import UniqueCFT.Model.Loop.Fixed
public import UniqueCFT.Limit.Orbit
public import UniqueCFT.Lattice.Inner.Saturation.Shift
import Mathlib.MeasureTheory.Group.Measure

/-! Shifting the log scale by a fixed displacement leaves the same
field and the same arm laws. A common full-measure family of radii is
transported without extracting a new subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem FixedArmLimit.translate (h : FixedArmLimit hμ hR α t) (hα : 0 < α) (u : ℝ) :
    FixedArmLimit hμ hR α (fun j => t j+u) := by
  have hu : ∀ᶠ _ : ℕ in atTop, |u| ≤ |u| := .of_forall fun _ => le_rfl
  refine ⟨?_,?_,h.scale,h.law,h.slope,h.arms.shift hα (u := fun _ => u) hu,?_⟩
  · simpa only [add_comm u] using tendsto_atTop_add_const_left atTop u h.late
  · obtain ⟨Δ,hΔ⟩ := h.scale
    have hf := transport_fixed h.field (r := fun _ => exp (-u))
      (fun _ => exp_pos _) (exp_pos (-u)) tendsto_const_nhds hΔ
    simpa only [neg_add_rev,exp_add] using hf
  obtain ⟨w,e,he,hw,hs⟩ := h.masked
  exact ⟨w,e,he,hw,Saturated.shift hs hα hw (u := fun _ => u) hu⟩

theorem translated_radii {q : ℝ → ℝ → ℝ}
    (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r) (u : ℝ) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν (fun j => t j+u) q r := by
  apply Selection.ae_exp_iff.mp
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) u).quasiMeasurePreserving.ae
    (Selection.ae_exp_iff.mpr hg)] with s hs
  change AtRadius ν t q (exp (u+s)) at hs
  constructor
  · intro x hx
    simpa only [exp_add,mul_assoc] using hs.excess x hx
  intro x y hx hy
  simpa only [exp_add,mul_assoc] using hs.contact x y hx hy

end UniqueCFT
end
