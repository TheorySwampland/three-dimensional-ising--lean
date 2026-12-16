module

public import UniqueCFT.Selection.PotentialMeasurement
public import UniqueCFT.Selection.PotentialDiagonal
public import UniqueCFT.Selection.PotentialIncrement
import Mathlib.Tactic.Linarith

/-! From the common translation identity to the integrated derivative
bound for the two log-radius labels. Integrability of the time kernel
at the center provides all the required domination. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
  {α a b t r s : ℝ} {M : ℝ → ℝ} {G J : ℝ × ℝ → ℝ}
  {H : (ℝ × ℝ) × Ω → ℝ} {ξ : Ω → ℝ}

theorem labelAverage.measurable (hξ : Measurable ξ) (hH : Measurable H) (s : ℝ) :
    Measurable (labelAverage α ν ξ H s) := by
  have hm : Measurable (Function.uncurry (fun z u => timeKernel α (s - ξ u) * H (z, u))) := by
    have hk := (continuous_timeKernel α).measurable
    unfold Function.uncurry
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Estimate the integrated log-radius derivatives at one time.
No derivative of the raw observation or its convolution kernel appears
among the assumptions. -/
theorem labelAverage.flux_le (hα : 0 < α) (hξ : Measurable ξ)
    (hc : KernelReading α (observationLaw a b ν) (ξ ∘ Prod.snd) H (M t))
    (hs : s ∈ Icc (-1 : ℝ) 1)
    (hm : ∀ v ∈ Icc (-1 : ℝ) 2,
      timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) H v = M (t + v))
    (hd : DifferentiableAt ℝ M (t + s))
    (hg : SquareSlope (labelAverage α ν ξ H s) G J a b r)
    (ht : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b, z ∈ upperSquare a b u →
      labelAverage α ν ξ H (s + u) (shiftLabel u z) =
        labelAverage α ν ξ H s (z.1 + u, z.2)) :
    (∫ z, G z + J z ∂labelSquare a b) ≤ deriv M (t + s) := by
  have := labelSquare.probability hg.width
  let F := labelAverage α ν ξ H
  let μ := labelSquare a b
  have hi : Integrable (fun z => timeKernel α (s - ξ z.2) * H z) (μ.prod ν) :=
    hc.shift hα (abs_le.mpr hs)
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hu'
    exact ⟨hu, hu'.le⟩
  have hj : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      Integrable (fun z => timeKernel α (s + u - ξ z.2) * H z) (μ.prod ν) := by
    filter_upwards [hpos] with u hu
    exact integrable_time_shift hα ((abs_of_pos hu.1).le.trans hu.2) hc.time hc.reading hi
  have hj' : ∀ᶠ u in 𝓝[>] (0 : ℝ), Integrable (F (s + u)) μ :=
    hj.mono fun _ hu => hu.integral_prod_left
  have hfi : ∀ᶠ u in 𝓝[>] (0 : ℝ), Integrable (diagonalRate F s u) μ :=
    hj'.mono fun u hu => (hu.sub hg.integrable).const_mul u⁻¹
  let W (z : ℝ × ℝ) := α * Real.exp α * ∫ u, |timeKernel α (s - ξ u) * H (z, u)| ∂ν
  have hw : Integrable W μ := hi.abs.integral_prod_left.const_mul _
  have hbound : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ, |diagonalRate F s u z| ≤ W z := by
    filter_upwards [hpos] with u hu
    filter_upwards [hi.prod_right_ae] with z hz
    exact timeAverage_rate hα hu.1 hu.2 hξ (hc.reading.comp measurable_prodMk_left) hz
  have hvalue (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 2)
      (hiv : Integrable (fun z => timeKernel α (v - ξ z.2) * H z) (μ.prod ν)) :
      (∫ z, F v z ∂μ) = M (t + v) := by
    rw [← hm v hv]
    exact (integral_prod _ hiv).symm
  refine hg.flux_le (labelAverage.measurable hξ hc.reading _) hw hfi hbound ht ?_
  apply diagonalRate.mean_limit hg.integrable hj'
    (hvalue _ ⟨hs.1, hs.2.trans (by norm_num)⟩ hi) _ hd
  filter_upwards [hj, hpos] with u hu hu'
  rw [add_assoc t]
  exact hvalue _ ⟨by linarith only [hs.1, hu'.1], by linarith only [hs.2, hu'.2]⟩ hu

/-- Build the observation window from absolute continuity on slices,
their lower estimates, and the common-translation identity. -/
theorem LabelWindow.of_translation (hα : 0 < α) (hξ : Measurable ξ) (hH : Measurable H)
    (hi : Integrable (fun z => timeKernel α (ξ z.2) * H z) (observationLaw a b ν))
    (hm : ∀ v ∈ Icc (-1 : ℝ) 2,
      timeAverage α (observationLaw a b ν) (ξ ∘ Prod.snd) H v = M (t + v))
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ M (t + s))
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ G J : ℝ × ℝ → ℝ,
      SquareSlope (labelAverage α ν ξ H s) G J a b r)
    (ht : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂labelSquare a b,
      z ∈ upperSquare a b u → labelAverage α ν ξ H (s + u) (shiftLabel u z) =
        labelAverage α ν ξ H s (z.1 + u, z.2)) :
    LabelWindow α a b r ν ξ H M t := by
  refine ⟨hξ, hH, hi, fun v hv => hm v ⟨hv.1, hv.2.trans (by norm_num)⟩, ?_⟩
  intro s hs
  obtain ⟨G, J, hg'⟩ := hg s hs
  have hc : KernelReading α (observationLaw a b ν) (ξ ∘ Prod.snd) H (M t) := by
    refine ⟨hξ.comp measurable_snd, hH, hi, ?_⟩
    simpa only [timeAverage, timeKernel, zero_sub, abs_neg, add_zero] using hm 0 (by norm_num)
  exact ⟨G, J, hg', labelAverage.flux_le hα hξ hc hs hm (hd _ hs) hg' (ht _ hs)⟩

end UniqueCFT.Selection
end
