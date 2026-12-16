module

public import UniqueCFT.Lattice.Loop.RetainedSlope

/-! The lower contact comparison is used at the original center only.
It controls the negative part of a retained slope against any constant
below the extended slope. The limiting net need not have finite slope
before this comparison is applied. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open TopologicalSpace MeasureTheory Set Filter Real Selection Selection.Loop Selection.FiniteArm
open Entropy Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {P : AngularProfile} {t : ℕ → ℝ} {k : ℕ → ℕ} {C y : ℝ}

namespace Entropy.Sweep.Inner.Saturation

theorem slope_unit_le [SeparableSpace H] (hΩ : ‖Ω‖ = 1) (hn : StraightNet Ω M 1) :
    ENNReal.ofReal (armSlope (netContact Ω M 1)) ≤ contactSlope (relativeCut Ω M 1) := by
  by_cases ht : contactSlope (relativeCut Ω M 1) = ⊤
  · rw [ht]; exact le_top
  have he := (relativeCut_identify hn hΩ one_pos ht).2
  rw [one_mul] at he
  exact he.ge

theorem relativeCut_fixed (hΩ : ‖Ω‖ = 1)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z)) {r : ℝ} (hr : 0 < r) :
    relativeCut Ω M r = relativeCut Ω M 1 := by
  funext a b
  have h := (hs _ hr).cut_scale hΩ hr 1 b a
  rw [mul_one,mul_comm r b,mul_comm r a] at h
  simpa only [relativeCut,mul_one] using h

end Entropy.Sweep.Inner.Saturation

namespace ContactTransfer.WindowTrials

theorem retained_lower (h : WindowTrials Ω M (fun j => exp (t j))) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (ht : Tendsto t atTop atTop) (hk : Tendsto k atTop atTop)
    (hr : Reserve P.p C P.η) (hy : 0 ≤ y)
    (hl : ENNReal.ofReal y ≤ contactSlope (relativeCut Ω M 1)) :
    Tendsto (fun j => ∫ s, max (y - cutSlope ν (retainedMask P.p C (P.scale (k j)))
      (t j+s)) 0 ∂timeMeasure P.α) atTop (𝓝 0) := by
  have := timeMeasure.probability P.kernel
  let w := fun j => retainedWeight P.p C (P.scale (k j))
  have hw : ∀ j, Mask (angleMask (w j)) (P.scale (k j)) :=
    fun j => (hr.retained (P.admissible _)).valid
  have he := (P.small.mono_right nhdsWithin_le_nhds).comp hk
  have hu := h.masked_lower ν hΩ hm hc ht hw
    (fun j => (P.admissible _).1.le) he P.kernel
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,hφ,hx⟩ := (hu.comp hψ).extract_slope
    (S := fun j s => maskedSlope ν (w (ψ j)) (t (ψ j)+s))
    (Eventually.of_forall fun s j a b ha hb =>
      (maskedArms_family ν (hw (ψ j)) (t (ψ j))).law s |>.bound a b ha.le hb.le)
  refine ⟨φ, integrated_gap
    (fun j => maskedSlope_integrable ν (hw (ψ (φ j))) P.kernel (t (ψ (φ j))))
    (fun j s => (maskedArms_law ν (hw (ψ (φ j))) _).slope_nonneg) hy ?_⟩
  filter_upwards [hx] with s h'
  rw [relativeCut_fixed hΩ hs (exp_pos s)] at h'
  exact hl.trans h'

end ContactTransfer.WindowTrials
end UniqueCFT
end
