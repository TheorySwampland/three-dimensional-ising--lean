module

public import UniqueCFT.Lattice.Loop.RetainedCenter
public import UniqueCFT.Lattice.Loop.RetainedLower
public import UniqueCFT.Selection.Loop.QuietShift

/-! Recovery of the saturated slope at a quiet endpoint. The selected
radius shift is used only to compare means. Window trials and strip
transfer are needed solely on the original sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer.WindowTrials

open MeasureTheory Set Filter Real TopologicalSpace Selection Selection.Loop Selection.FiniteArm
open Entropy Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {ν : CriticalState}
    {P : AngularProfile} {t : ℕ → ℝ} {k T L : ℕ → ℕ} {J : ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    {C B D K c r A δ y : ℝ}
    (h : WindowTrials Ω M (fun j => exp (t j)))
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T L k t)
    (hr : Reserve P.p C P.η)
    (hd : Transport P (retainedReading ν P.α P.p C) (pairReading ν P.α) J W B D K c r)
    (hl : LateLower (fun ε u => retainedReading ν P.α P.p C ε u - pairReading ν P.α u)
      P.η A δ) (hδ : 0 < δ)
    (hx : ∀ s, Tendsto (fun j => pairLog (planeEntropy ν) (t j + s)) atTop (𝓝 y))

include h hΩ hm hc hs hk ht hr hd hl hδ hx

theorem quiet_mean (hy : ENNReal.ofReal y ≤ contactSlope (relativeCut Ω M 1)) :
    Tendsto (fun j => retainedReading ν P.α P.p C (P.scale (k j)) (t j)) atTop (𝓝 y) := by
  obtain ⟨ξ,hξ,hgap⟩ := hd.quiet_shift hk ht hl hδ (hr.reading_antitone ν P.kernel)
  have hb : ∀ᶠ j in atTop, |ξ j| ≤ |P.a| + |P.b| := by
    refine Eventually.of_forall fun j => abs_le.mpr ⟨?_,?_⟩
    · linarith only [(hξ j).1, neg_le_abs P.a, abs_nonneg P.b]
    · linarith only [(hξ j).2, le_abs_self P.b, abs_nonneg P.a]
  have hupper := hgap.add (pairReading_shifted P.kernel hx hb)
  simp only [sub_add_cancel,zero_add] at hupper
  obtain ⟨_,_,hn⟩ := planePairLog_bounds ν
  have hp := ge_of_tendsto' (hx 0) (fun _ => (hn _).1)
  have hneg := h.retained_lower ν hΩ hm hc hs ht.time hk hr hp hy
  exact smooth_recenter (F := fun j => cutSlope ν (retainedMask P.p C (P.scale (k j)))) P.kernel
    (fun j => (hr.retained (P.admissible _)).slope_measurable ν)
    (fun j u => (timeMeasure.integrable_iff P.kernel _).mpr
      ((hr.retained (P.admissible _)).slope_weighted ν P.kernel u)) hneg hb hupper

variable [SeparableSpace H]

theorem quiet_saturated (hg : PlanarRigid Ω M) (hy : armSlope (netContact Ω M 1) = y) :
    Saturated (timeMeasure P.α)
      (fun j s => maskedArms ν (retainedWeight P.p C (P.scale (k j))) (t j+s))
      (netContact Ω M 1) := by
  have hu := slope_unit_le hΩ (hm.straight hΩ hg (hc 1 zero_lt_one))
  rw [hy] at hu
  have hmean := h.quiet_mean hΩ hm hc hs hk ht hr hd hl hδ hx hu
  rw [← hy] at hmean
  exact h.masked_saturated ν hΩ hm hg hc ht.time
    (ε := fun j => P.scale (k j)) (fun j => (hr.retained (P.admissible _)).valid)
    (fun j => (P.admissible _).1.le)
    ((P.small.mono_right nhdsWithin_le_nhds).comp hk) P.kernel hs hmean

theorem quiet_retained (hg : PlanarRigid Ω M) (hy : armSlope (netContact Ω M 1) = y)
    (hp : P.p ≤ 1/12) : RetainedLimit ν P C t := by
  have hu := h.quiet_saturated hΩ hm hc hs hk ht hr hd hl hδ hx hg hy
  rw [← hy] at hx
  exact RetainedLimit.of_saturated hr hp hl hδ ht.time hk hu hx

/-- The lower comparison need not assume any finite contact bound.
The quiet mean supplies finiteness and the matching upper bound. -/
theorem quiet_unit (hg : PlanarRigid Ω M)
    (hy : ENNReal.ofReal y ≤ contactSlope (relativeCut Ω M 1)) :
    armSlope (netContact Ω M 1) = y := by
  have hmean := h.quiet_mean hΩ hm hc hs hk ht hr hd hl hδ hx hy
  let w := fun j => retainedWeight P.p C (P.scale (k j))
  have hw : ∀ j, Mask (angleMask (w j)) (P.scale (k j)) :=
    fun j => (hr.retained (P.admissible _)).valid
  have hb := h.masked_budget ν hΩ hm hg hc ht.time hw
    (fun _ => (P.admissible _).1.le)
    ((P.small.mono_right nhdsWithin_le_nhds).comp hk) P.kernel hmean
  have hn := hm.straight hΩ hg (hc 1 zero_lt_one)
  refine le_antisymm (hb.unit_le P.kernel hΩ hn hs) ?_
  obtain ⟨hu,hu'⟩ := hb.unit hΩ hn hs
  have hh := hy.trans (relativeCut_slope_le one_pos hu)
  rw [one_mul] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hu'.slope_nonneg).mp hh

theorem quiet_retained_lower (hg : PlanarRigid Ω M)
    (hy : ENNReal.ofReal y ≤ contactSlope (relativeCut Ω M 1))
    (hp : P.p ≤ 1/12) : RetainedLimit ν P C t :=
  h.quiet_retained hΩ hm hc hs hk ht hr hd hl hδ hx hg
    (h.quiet_unit hΩ hm hc hs hk ht hr hd hl hδ hx hg hy) hp

end UniqueCFT.ContactTransfer.WindowTrials
end
