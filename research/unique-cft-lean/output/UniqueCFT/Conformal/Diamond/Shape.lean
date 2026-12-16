module

public import UniqueCFT.Conformal.Diamond.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation and limits over a fixed compact probability window.
Only the parameter derivative and the translated tests are differentiated.
The width can therefore be set to zero after differentiation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter MeasureTheory QFTInfra.Foundation Set
open scoped Topology

/-- Probability distribution of the rescaled coordinates of a field
window, including the extra real-time convolution when present. -/
structure Shape where
  μ : Measure (Point 2)
  probability : IsProbabilityMeasure μ
  compact : ∃ K : Set (Point 2), IsCompact K ∧ ∀ᵐ z ∂μ, z ∈ K

attribute [instance] Shape.probability

namespace Shape

variable {E : Type*} [NormedAddCommGroup E] (w : Shape)

theorem integrable {f : Point 2 → E} (hf : Continuous f) : Integrable f w.μ := by
  obtain ⟨K, hK, ha⟩ := w.compact
  obtain ⟨C, hc⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ha.mono hc)

private theorem local_bound {F : ℝ × Point 2 → E} (hf : Continuous F) :
    ∃ C : ℝ, ∀ᵐ z ∂w.μ, ∀ t ∈ Icc (-1 : ℝ) 1, ‖F (t,z)‖ ≤ C := by
  obtain ⟨K, hK, ha⟩ := w.compact
  obtain ⟨C, hc⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨C, ha.mono fun z hz t ht => hc (t,z) ⟨ht, hz⟩⟩

variable [NormedSpace ℝ E]

/-- The value at width zero is obtained by dominated convergence. -/
theorem tendsto_average {F : ℝ × Point 2 → E} (hf : Continuous F) :
    Tendsto (fun h => ∫ z, F (h,z) ∂w.μ) (𝓝[>] 0) (𝓝 (∫ z, F (0,z) ∂w.μ)) := by
  obtain ⟨C, hc⟩ := w.local_bound hf
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun h =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _) (Eventually.of_forall fun z =>
      (hf.comp (continuous_id.prodMk continuous_const)).tendsto 0)
  filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with h hh
  exact hc.mono fun z hz => hz h hh

/-- Differentiate a family on a fixed window when the derivative is
jointly continuous on time and rescaled position. -/
theorem hasDerivAt_average {F G : ℝ × Point 2 → E} (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ t z, HasDerivAt (fun s => F (s,z)) (G (t,z)) t) :
    HasDerivAt (fun t => ∫ z, F (t,z) ∂w.μ) (∫ z, G (0,z) ∂w.μ) 0 := by
  obtain ⟨C, hc⟩ := w.local_bound hg
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => F (t,z)) (F' := fun t z => G (t,z)) (x₀ := (0 : ℝ))
    (μ := w.μ) (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun _ =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (w.integrable (hf.comp (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hc
    (integrable_const _) (Eventually.of_forall fun z t _ => hd t z)
  exact h.2

end Shape
end UniqueCFT.Diamond
end
