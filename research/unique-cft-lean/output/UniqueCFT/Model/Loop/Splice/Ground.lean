module

public import UniqueCFT.Lattice.Repair.Host
public import UniqueCFT.Model.Loop.Splice.Inward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform estimate for the fixed reversed contact. The common
depth is chosen before any of the total radii or sweep angles.
The comparison of the limiting charges uses the ordinary disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation GNS.Spectrum Entropy.Repair.Warp
open Entropy.Sweep.Splice Entropy.Sweep.Splice.Inward
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α η : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

def InwardFamily (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (α : ℝ) : Prop :=
  ∀ v, FixedArmLimit hμ hR α v →
    (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
    ∀ b d : ℝ, 0 < b → 1024*curvature*b ≤ 1 → 0 < d → 16*d ≤ b*(1/2000) →
      InwardTransfer hμ hR v (1/2000) b 10000 d

theorem ground_of_transfer (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hi : InwardFamily hμ hR α) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∀ g₀ d, Host ε g₀ d → ∃ᶠ L in atTop, ∀ᶠ n in atTop,
        Curve.reading (planeEntropy ν) (exp (v n)) (ground (1/2000) (10^6*ε) 10000 d L)
          (right (1/2000) (10^6*ε) 10000 d)
          (left (1/2000) (10^6*ε) 10000 d L) < η*ε := by
  obtain ⟨_,hs⟩ := h.scale
  have hf := GNS.reconstructed_fractional hμ hR hs
  obtain ⟨k,hk,hk'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.short_wings hα hf curvature_pos.le (show 0 < η/2000000 by positivity))
  change 0 < k at hk
  filter_upwards [Ioc_mem_nhdsGT (show 0 < k/2000000 by positivity),
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/10^18)] with ε hε he v hv ha g₀ d hh
  have hb : 10^6*ε ∈ Ioo 0 k := by
    constructor <;> linarith only [hk,hε.1,hε.2]
  have ht := hi v hv ha _ d hb.1
    (by unfold curvature; linarith only [he.2]) hh.depth (by linarith only [hh.width])
  apply (Filter.Frequently.mono ht)
  intro L hL
  have hr : (0:ℝ) < 1/2000 := by norm_num
  have hw := windows hr (10^6*ε) L
  have hm := hk' hb _ 1 hr ⟨zero_lt_one,le_rfl⟩ _ _ hw.left hw.right hw.left_bound hw.right_bound
    (backward_subset _ _ _) (forward_subset _ _)
  have hq := (ENNReal.le_ofReal_iff_toReal_le hL.1
    (show 0 ≤ η/2000000*1*(10^6*ε) from mul_nonneg (by positivity) hb.1.le)).mp
      ((charge_bound (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
        (GNS.completed_cover hμ hR 1) (GNS.completed_rigid hμ hR) hr (10^6*ε) 10000 d L).trans hm)
  exact hL.2.eventually_lt_const (hq.trans_lt (by linarith only [mul_pos hη hε.1]))

end UniqueCFT.FixedArmLimit
end
