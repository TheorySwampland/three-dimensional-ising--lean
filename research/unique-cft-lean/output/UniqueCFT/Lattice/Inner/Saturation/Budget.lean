module

public import UniqueCFT.Lattice.Inner.Saturation.Reading
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A finite budget for the retained angles gives finite straight-arm
laws almost everywhere and the real weighted lower bound. The subtracted
reading may converge independently of the arm probes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Set Real Selection Entropy Entropy.Sweep Entropy.Sweep.Inner
open Entropy.Sweep.Inner.Saturation TopologicalSpace
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {t ε : ℕ → ℝ}
    {α y z : ℝ} {w : ℕ → ℝ → ℝ}

namespace Entropy.Sweep.Inner.Saturation

/-- Physical slope expressed in units of the shifted radius. -/
def netSlope (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (s : ℝ) :=
  exp s * armSlope (netContact Ω M (exp s))

/-- The almost-everywhere finite law and its time integral. -/
structure NetBudget (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (α y : ℝ) : Prop where
  finite : ∀ᵐ s : ℝ, ContactBound Ω M (exp s) (armSlope (netContact Ω M (exp s))) ∧
    ArmLaw (netContact Ω M (exp s)) (armSlope (netContact Ω M (exp s)))
  integrable : Integrable (netSlope Ω M) (timeMeasure α)
  bound : (∫ s, netSlope Ω M s ∂timeMeasure α) ≤ y

theorem NetBudget.subtract (h : NetBudget Ω M α y) (hα : 0 < α)
    {X : ℝ → ℝ} (hx : Integrable X (timeMeasure α)) :
    (∫ s, timeKernel α s * (netSlope Ω M s - X s)) ≤
      y - ∫ s, timeKernel α s * X s := by
  rw [← timeMeasure.integral hα,← timeMeasure.integral hα,integral_sub h.integrable hx]
  exact sub_le_sub h.bound le_rfl

theorem netBudget_of_integral [SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (hn : ∀ s, StraightNet Ω M (exp s)) (hα : 0 < α)
    (hm : AEMeasurable (fun s => contactSlope (relativeCut Ω M (exp s))) (timeMeasure α))
    (hy : 0 ≤ y)
    (hf : (∫⁻ s, contactSlope (relativeCut Ω M (exp s)) ∂timeMeasure α) ≤ ENNReal.ofReal y) :
    NetBudget Ω M α y := by
  have hi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf
  have hfin := ae_lt_top' hm hi
  have he : (fun s => (contactSlope (relativeCut Ω M (exp s))).toReal) =ᵐ[timeMeasure α]
      netSlope Ω M := by
    filter_upwards [hfin] with s hs
    obtain ⟨hl,he⟩ := relativeCut_identify (hn s) hΩ (exp_pos s) hs.ne
    rw [he,ENNReal.toReal_ofReal (mul_nonneg (exp_pos s).le hl.slope_nonneg)]
    rfl
  refine ⟨?_,(integrable_toReal_of_lintegral_ne_top hm hi).congr he,?_⟩
  · apply (timeMeasure.ae_iff hα).mp
    filter_upwards [hfin] with s hs
    have hb := relativeCut_bound (hn s) hΩ (exp_pos s) hs.ne
    have hl := (relativeCut_identify (hn s) hΩ (exp_pos s) hs.ne).1.sharp
    refine ⟨?_,hl⟩
    intro u v hu hv
    rw [← hb.ofReal_netContact hu hv]
    exact ENNReal.ofReal_le_ofReal (hl.bound _ _ hu.le hv.le)
  · rw [← integral_congr_ae he,integral_toReal hm hfin]
    exact (ENNReal.le_ofReal_iff_toReal_le hi hy).mp hf

end Entropy.Sweep.Inner.Saturation

namespace ContactTransfer.WindowTrials

variable [SeparableSpace H]
    (h : WindowTrials Ω M (fun j => exp (t j))) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (ht : Tendsto t atTop atTop)
    (hw : ∀ j, Mask (angleMask (w j)) (ε j)) (hε : ∀ j, 0 ≤ ε j)
    (he : Tendsto ε atTop (𝓝 0)) (hα : 0 < α)

include h hΩ hm hr hc ht hw hε he hα

theorem masked_budget
    (hy : Tendsto (fun j => Loop.smooth α (maskedSlope ν (w j)) (t j)) atTop (𝓝 y)) :
    NetBudget Ω M α y := by
  have hf := h.masked_fatou ν hΩ hm hc ht hw hε he hα
  rw [← timeMeasure.lintegral,(ENNReal.tendsto_ofReal hy).liminf_eq] at hf
  have hp : 0 ≤ y := by
    apply ge_of_tendsto' hy
    intro j
    rw [← timeMeasure.smooth hα]
    exact integral_nonneg fun s => (maskedArms_law ν (hw j) (t j+s)).slope_nonneg
  exact netBudget_of_integral hΩ (fun s => hm.straight hΩ hr (hc _ (exp_pos s))) hα
    (h.masked_lower ν hΩ hm hc ht hw hε he hα).slope_measurable hp hf

/-- A convergent signed cost suffices. In particular one can first pass
to a sequence realizing a finite lower limit of the cost. -/
theorem masked_difference {X : ℝ → ℝ} {x : ℕ → ℝ}
    (hi : Integrable X (timeMeasure α))
    (hx : Tendsto x atTop (𝓝 (∫ s, timeKernel α s * X s)))
    (hz : Tendsto (fun j => Loop.smooth α (maskedSlope ν (w j)) (t j) - x j)
      atTop (𝓝 z)) :
    NetBudget Ω M α (z + ∫ s, timeKernel α s * X s) ∧
      (∫ s, timeKernel α s * (netSlope Ω M s - X s)) ≤ z := by
  have hy := hz.add hx
  simp only [sub_add_cancel] at hy
  have hb := h.masked_budget ν hΩ hm hr hc ht hw hε he hα hy
  exact ⟨hb,by simpa only [add_sub_cancel_right] using hb.subtract hα hi⟩

end ContactTransfer.WindowTrials
end UniqueCFT
end
