module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Positive eigenvalues on the unit interval yield a finite energy measure. -/

public section
noncomputable section
namespace NonzeroQFT

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- Push the positive eigenvalues forward by `-log`. The atom at zero makes no
contribution to a positive-time moment. -/
theorem exists_finiteEnergyMeasure (ν : FiniteMeasure (Icc (0 : ℝ) 1)) :
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 < t →
      (∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ : Measure ℝ≥0)) =
        ∫ x, (x : ℝ) ^ t ∂(ν : Measure (Icc (0 : ℝ) 1)) := by
  let s : Set (Icc (0 : ℝ) 1) := {x | 0 < (x : ℝ)}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_subtypeVal
  let energy (x : Icc (0 : ℝ) 1) : ℝ≥0 := (-Real.log (x : ℝ)).toNNReal
  have henergy : Measurable energy := by
    dsimp [energy]
    fun_prop
  refine ⟨(ν.restrict s).map energy, ?_⟩
  intro t ht
  have hexp : Continuous (fun E : ℝ≥0 => Real.exp (-t * (E : ℝ))) := by fun_prop
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.restrict_measure_eq,
    integral_map henergy.aemeasurable hexp.measurable.aestronglyMeasurable,
    ← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ s
    · have hxpos : 0 < (x : ℝ) := hx
      simp only [indicator_of_mem hx, energy]
      rw [Real.rpow_def_of_pos hxpos,
        Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)),
        neg_mul_neg, mul_comm]
    · have hxzero : (x : ℝ) = 0 := le_antisymm (le_of_not_gt hx) x.property.1
      simp only [indicator_of_notMem hx, hxzero, Real.zero_rpow ht.ne']

/-- A right-continuous Laplace transform identity for a finite measure extends to zero. -/
theorem finiteEnergyIntegral_eq_zeroTime (ρ : FiniteMeasure ℝ≥0) {F : ℝ → ℝ}
    (hF : ContinuousWithinAt F (Ici 0) 0)
    (h : ∀ t : ℝ, 0 < t →
      (∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ : Measure ℝ≥0)) = F t) :
    (∫ E : ℝ≥0, Real.exp (-(0 : ℝ) * (E : ℝ)) ∂(ρ : Measure ℝ≥0)) = F 0 := by
  have hpos : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, 0 < t := self_mem_nhdsWithin
  have hcont : ContinuousWithinAt (fun t : ℝ =>
      ∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ : Measure ℝ≥0)) (Ioi 0) 0 := by
    refine continuousWithinAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const 1) ?_
    · exact Eventually.of_forall fun t =>
        (show Continuous (fun E : ℝ≥0 => Real.exp (-t * (E : ℝ))) by fun_prop).aestronglyMeasurable
    · exact hpos.mono fun t ht => ae_of_all _ fun E => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) E.property
    · exact ae_of_all _ fun E =>
        (show Continuous (fun t : ℝ => Real.exp (-t * (E : ℝ))) by fun_prop).continuousWithinAt
  have hlim := (hF.mono Ioi_subset_Ici_self).tendsto
  exact tendsto_nhds_unique hcont.tendsto (hlim.congr' (hpos.mono fun t ht => (h t ht).symm))

end NonzeroQFT
