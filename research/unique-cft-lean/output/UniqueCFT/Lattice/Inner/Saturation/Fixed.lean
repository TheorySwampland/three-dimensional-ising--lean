module

public import UniqueCFT.Lattice.Inner.Saturation.Budget
public import UniqueCFT.Entropy.Inner.Saturation.Equality
public import UniqueCFT.Entropy.Contact.Scale

/-! The equality case for a dilation-fixed planar net. Finite budget
at almost every radius suffices even for the unit-radius arm law. The
conclusion is for the retained contacts, not the unmasked error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Set Real Selection Entropy Entropy.Sweep Entropy.Sweep.Inner
open Entropy.Sweep.Inner.Saturation TopologicalSpace
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {t ε : ℕ → ℝ}
    {α y : ℝ} {w : ℕ → ℝ → ℝ}

namespace Entropy.Sweep.Inner.Saturation

/-- Transport from a single good positive radius to the unit disk. -/
theorem NetBudget.unit [SeparableSpace H] (h : NetBudget Ω M α y) (hΩ : ‖Ω‖ = 1)
    (hn : StraightNet Ω M 1)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) :
    ContactBound Ω M 1 (armSlope (netContact Ω M 1)) ∧
      ArmLaw (netContact Ω M 1) (armSlope (netContact Ω M 1)) := by
  obtain ⟨s,hs,hl⟩ := h.finite.exists
  have hb := (hscale _ (exp_pos s)).bound_scale hΩ (exp_pos s) (r := 1)
    (g := armSlope (netContact Ω M (exp s))) (by rwa [mul_one])
  have hl' := (hn.armLaw hΩ (mul_nonneg (exp_pos s).le hl.slope_nonneg) hb).sharp
  refine ⟨?_,hl'⟩
  intro a b ha hb'
  rw [← hb.ofReal_netContact ha hb']
  exact ENNReal.ofReal_le_ofReal (hl'.bound _ _ ha.le hb'.le)

theorem NetBudget.fixed [SeparableSpace H] (h : NetBudget Ω M α y) (hΩ : ‖Ω‖ = 1)
    (hn : StraightNet Ω M 1)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) :
    FixedContact (timeMeasure α) (fun s => relativeCut Ω M (exp s)) (netContact Ω M 1) := by
  obtain ⟨hb,hl⟩ := h.unit hΩ hn hscale
  intro a b ha hb'
  filter_upwards with s
  have hs := (hscale _ (exp_pos s)).cut_scale hΩ (exp_pos s) 1 b a
  rw [mul_one,mul_comm (exp s) b,mul_comm (exp s) a] at hs
  exact hs.trans ((hb.ofReal_netContact hb' ha).symm.trans
    (congrArg ENNReal.ofReal (hl.symm hb'.le ha.le)))

theorem NetBudget.fixed_slope [SeparableSpace H] (h : NetBudget Ω M α y) (hΩ : ‖Ω‖ = 1)
    (hn : StraightNet Ω M 1)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) :
    ∀ᵐ s : ℝ, netSlope Ω M s = armSlope (netContact Ω M 1) := by
  have hl := (h.unit hΩ hn hscale).2
  filter_upwards [h.finite] with s hs
  have ht := (hscale _ (exp_pos s)).slope_scale hΩ (exp_pos s) (r := 1)
    (g := armSlope (netContact Ω M (exp s))) (by rw [mul_one]; exact hs.2) hl
  rwa [mul_one] at ht

/-- The budget also bounds the actual unit slope
whenever the limiting net is fixed. -/
theorem NetBudget.unit_le [SeparableSpace H] (h : NetBudget Ω M α y) (hα : 0 < α)
    (hΩ : ‖Ω‖ = 1) (hn : StraightNet Ω M 1)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) :
    armSlope (netContact Ω M 1) ≤ y := by
  let := timeMeasure.probability hα
  have ht := (timeMeasure.ae_iff hα).mpr (h.fixed_slope hΩ hn hscale)
  have hb := h.bound
  rw [integral_congr_ae (show netSlope Ω M =ᵐ[timeMeasure α]
    (fun _ => armSlope (netContact Ω M 1)) from ht)] at hb
  simpa only [integral_const,probReal_univ,one_smul] using hb

end Entropy.Sweep.Inner.Saturation

namespace ContactTransfer.WindowTrials

/-- The retained slope, all half-infinite arm costs, and every finite
contact converge in L¹ against the two-sided kernel at equality. -/
theorem masked_saturated [SeparableSpace H]
    (h : WindowTrials Ω M (fun j => exp (t j))) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (ht : Tendsto t atTop atTop)
    (hw : ∀ j, Mask (angleMask (w j)) (ε j)) (hε : ∀ j, 0 ≤ ε j)
    (he : Tendsto ε atTop (𝓝 0)) (hα : 0 < α)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (hy : Tendsto (fun j => Loop.smooth α (maskedSlope ν (w j)) (t j))
      atTop (𝓝 (armSlope (netContact Ω M 1)))) :
    Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) (netContact Ω M 1) := by
  let := timeMeasure.probability hα
  have hb := h.masked_budget ν hΩ hm hr hc ht hw hε he hα hy
  have hn := hm.straight hΩ hr (hc 1 zero_lt_one)
  exact (h.masked_lower ν hΩ hm hc ht hw hε he hα).saturated
    (fun j => maskedArms_family ν (hw j) (t j))
    (fun j => maskedSlope_integrable ν (hw j) hα (t j))
    (hb.unit hΩ hn hscale).2 (hb.fixed hΩ hn hscale)
    (hy.congr fun j => (timeMeasure.smooth hα _ _).symm)

end ContactTransfer.WindowTrials
end UniqueCFT
end
