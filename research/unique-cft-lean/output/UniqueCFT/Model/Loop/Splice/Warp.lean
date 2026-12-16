module

public import UniqueCFT.Model.Loop.Splice.Bent
public import UniqueCFT.Model.Loop.Splice.Ground
public import UniqueCFT.Lattice.Repair.Exchange
import Mathlib.Tactic.Positivity

/-! A single lattice threshold for all bent sweeps in the repair
band. Each of the two transfer hypotheses is used only for a fixed
geometry chosen before the threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation GNS.Spectrum Entropy.Repair.Warp
open Entropy.Repair.BackPlace (Controls)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α η : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem warp_estimate (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hi : InwardFamily hμ hR α) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∀ᶠ n in atTop, ∀ β ∈ Icc (ε/4) ε, ∀ T ∈ Icc (4:ℝ) 8,
        ∃ g ρ, g.T = T ∧ Controls g β (10^6*ε) ρ ∧
          Anchor.exchange (planeEntropy ν) (magnify (exp (v n)) (active g))
            (magnify (exp (v n)) (first g)) (magnify (exp (v n)) (last g ρ)) ≤ η*ε := by
  have he : 0 < η/3 := by positivity
  filter_upwards [h.bent_estimate hα he,h.ground_of_transfer hα hi he,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/10^13)] with ε hf hl hs v hv ha
  obtain ⟨g₀,d,hh⟩ := exists_host hs.1 hs.2
  have hN : Tendsto (fun n => exp (v n)) atTop atTop := tendsto_exp_atTop.comp hv.late
  exact hh.exchange ν hN (fun _ => exp_pos _) hη (hf v hv ha g₀ d hh) (hl v hv ha g₀ d hh)

end UniqueCFT.FixedArmLimit
end
