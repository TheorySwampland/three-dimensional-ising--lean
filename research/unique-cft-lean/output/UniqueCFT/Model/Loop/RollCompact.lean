module

public import UniqueCFT.Model.Loop.RollShift
import Mathlib.Tactic.Linarith

/-! Uniformly bounded displacements of the log mesh preserve all
fixed-arm data, even if the displacements do not converge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem bounded_shift (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (v : ℕ → ℝ) (B : ℝ) (hb : ∀ j, |v j| ≤ B) :
    FixedArmLimit hμ hR α (fun j => t j + v j) := by
  have hu : ∀ᶠ j in atTop, |v j| ≤ B := .of_forall hb
  refine ⟨?_,?_,h.scale,h.law,h.slope,h.arms.shift hα hu,?_⟩
  · apply tendsto_atTop_mono _ (tendsto_atTop_add_const_left atTop (-B) h.late)
    intro j
    linarith only [(abs_le.mp (hb j)).1]
  · obtain ⟨Δ,hΔ⟩ := h.scale
    have hr (j : ℕ) : exp (-v j) ∈ Icc (exp (-B)) (exp B) :=
      ⟨exp_le_exp.mpr (neg_le_neg (abs_le.mp (hb j)).2),
        exp_le_exp.mpr (by linarith only [(abs_le.mp (hb j)).1])⟩
    have hf := transport_fixed_compact h.field isCompact_Icc
      (fun _ hx => (exp_pos _).trans_le hx.1) hr hΔ
    simpa only [neg_add_rev,exp_add] using hf
  obtain ⟨w,e,he,hw,hs⟩ := h.masked
  exact ⟨w,e,he,hw,Saturated.shift hs hα hw hu⟩

end UniqueCFT.FixedArmLimit
end
