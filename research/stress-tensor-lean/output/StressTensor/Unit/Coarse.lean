module

public import StressTensor.Unit.Cutoff
public import StressTensor.Unit.Ratio.Main
public import StressTensor.Contact.CoarseScale

/-! Two-scale exterior comparison for the actual centered affine cells.
The physical cutoff exponent can be chosen after the power comparison.
Only the inner limit in R depends on the chosen relative width h. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (profile)
open StressTensor.Affine.Locality (Tail)
open StressTensor.Mirror (Scalar)
open StressTensor.Contact (coarseSide coarseCutoff coarseSide_odd coarse_cutoff_large
  coarse_width_tendsto)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {ℓ : ℝ × ℝ} {j : Channel}
    {l ω ω' δ τ u : ℝ} {F : Tensor → Cell} {N : ℕ}

theorem SideEstimate.channel (he : SideEstimate ν ℓ j l ω δ τ N)
    (h : Regime l ω δ τ) (hw : 0 < ω') : Ratio.ChannelEstimate ν ℓ j ω' δ τ N := by
  obtain ⟨C,hC,hc⟩ := he
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (coarse_cutoff_large hw).eventually (eventually_ge_atTop 4)] with r hr hm
  have ht := coarse_width_tendsto (show 0 < r from hr)
  filter_upwards [ht.eventually hc, ((lift_cutoff_tendsto h).comp ht).eventually
    (eventually_ge_atTop (coarseCutoff ω' r))] with R hs hg
  exact hs (coarseSide_odd r R) _ hm hg

/-- A uniform comparison at every physical cutoff, including those
where the original power-width support would not fit. -/
theorem channel_estimate (hcal : CalibratedSigned ν z L K F u ℓ)
    (j : Channel) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (h : Regime l ω δ τ) (hp : (profile ν l ω j.polarization).Size ν l ω)
    (w : (profile ν l ω j.polarization).Witness ν z L j τ)
    (q : Scalar ν j δ) (ht : Tail ν j.polarization) (hN : 3 < N) :
    Ratio.ChannelEstimate ν ℓ j ω δ τ N :=
  (side_estimate hcal j hl h hp w q ht hN).channel h h.cutoff_pos

end StressTensor.Unit
end
