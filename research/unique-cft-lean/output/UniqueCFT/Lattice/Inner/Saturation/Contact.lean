module

public import UniqueCFT.Lattice.Inner.Saturation.Transfer
public import UniqueCFT.Lattice.ContactTransfer.Endpoint
public import UniqueCFT.Entropy.Inner.Saturation.Measurable

/-! The clipped lower estimate for the actual limiting operator net.
The arguments work for every positive radius interval, or directly in
the two-sided time probability, and allow an infinite contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer.WindowTrials

open Entropy Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open MeasureTheory Set Real Filter Selection
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N ε : ℕ → ℝ}
    {a b α l C : ℝ} {m : ℕ → ℝ → ℂ → ℝ}
    (h : WindowTrials Ω M N) (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r) (hN : Tendsto N atTop atTop)
    (hpos : ∀ j, 0 < N j)
    (hw : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)

include h hΩ hm hc hN hpos hw hε he ha hb hC

theorem masked_interval (hl : 0 < l) (R : ℝ) :
    Tendsto (fun j => ∫ r in Icc l R,
      max (clip C (cutContact Ω M r 0 (b*r) (a*r)) -
        maskedContact (planeEntropy ν) N m a b j r) 0) atTop (𝓝 0) := by
  have hd := h.detects ν hΩ hm hc hN Measure.restrict_le_self.absolutelyContinuous
    (ae_restrict_mem measurableSet_Ioi) ha hb
  exact hd.interval (aemeasurable_cutContact hΩ hm hc ha hb) endpointProbe_window
    ha.le hb.le hN hpos hw hε he hC hl R

theorem masked_time (hα : 0 < α) :
    Tendsto (fun j => ∫ s,
      max (clip C (cutContact Ω M (exp s) 0 (b*exp s) (a*exp s)) -
        maskedContact (planeEntropy ν) N m a b j (exp s)) 0 ∂timeMeasure α)
      atTop (𝓝 0) := by
  have hd := h.detects ν hΩ hm hc hN Measure.restrict_le_self.absolutelyContinuous
    (ae_restrict_mem measurableSet_Ioi) ha hb
  exact hd.time (aemeasurable_cutContact hΩ hm hc ha hb) endpointProbe_window
    ha.le hb.le hN hpos hw hε he hC hα

end UniqueCFT.ContactTransfer.WindowTrials
end
