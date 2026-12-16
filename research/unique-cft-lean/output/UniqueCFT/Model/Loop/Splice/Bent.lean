module

public import UniqueCFT.Lattice.Repair.Host
public import UniqueCFT.Model.Loop.Splice.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical aperture of the first window is fixed over the
whole repair band. Its lattice price becomes small at a common
threshold, with arbitrarily large tail cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse Metric
open Entropy.Sweep.Inner.Saturation GNS.Spectrum Entropy.Repair.Warp
open Entropy.Sweep.Splice
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α η : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem bent_estimate (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∀ g₀ d, Host ε g₀ d → ∃ᶠ L in atTop, ∀ᶠ n in atTop,
        Curve.reading (planeEntropy ν) (exp (v n)) (ball 0 (Geometry.RepairRadius.small (1/1000)))
          (tail g₀ (Geometry.RepairRadius.small (1/1000)) (bentWidth (1/1000) (10^6*ε)) L)
          (head g₀ (Geometry.RepairRadius.small (1/1000)) (bentWidth (1/1000) (10^6*ε))) < η * ε := by
  obtain ⟨k,hk,hk'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.compact_splice hα (show 0 < η/2000000 by positivity))
  change 0 < k at hk
  filter_upwards [Ioc_mem_nhdsGT (show 0 < k/2000000 by positivity)]
    with ε hε v hv ha g₀ d hh
  let b := bentWidth (1/1000) (10^6*ε)
  have hb : b ∈ Ioo 0 k := by
    unfold b bentWidth
    constructor <;> linarith only [hk,hε.1,hε.2]
  apply (hk' hb v hv ha g₀ _ hh.guard).mono
  intro L hL
  filter_upwards [hL] with n hn
  apply hn.trans_le
  unfold b bentWidth
  linarith only [mul_pos hη hε.1]

end UniqueCFT.FixedArmLimit
end
