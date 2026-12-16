module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Approximation in a space of countably many real coordinates

A measurable map onto its image need only generate the original sigma
algebra. Push the probability measure forward before using regularity
and density of bounded continuous functions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Filter
open scoped Topology ENNReal

section
variable {X : Type*} [m : MeasurableSpace X] {P : Measure X}

/-- Every L² vector can be approximated by a bounded continuous function
of a generating family of real coordinates. -/
theorem exists_coordinate_approximation [IsFiniteMeasure P] {e : X → ℕ → ℝ} (he : Measurable e)
    (hm : m ≤ MeasurableSpace.comap e inferInstance) (f : Lp ℝ 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : BoundedContinuousFunction (ℕ → ℝ) ℝ) (u : Lp ℝ 2 P), dist f u < ε ∧ ⇑u =ᵐ[P] ⇑g ∘ e := by
  have hp : MeasurePreserving e P (P.map e) := ⟨he, rfl⟩
  have hf := (Lp.stronglyMeasurable f).measurable.mono hm le_rfl
  obtain ⟨F, hF, hFe⟩ := hf.exists_eq_measurable_comp
  have hi : MemLp F 2 (P.map e) := by
    rw [memLp_map_measure_iff hF.aestronglyMeasurable he.aemeasurable, ← hFe]
    exact Lp.memLp _
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hp
  have hJ : J (hi.toLp F) = f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp).trans ?_)
    exact Filter.EventuallyEq.of_eq hFe.symm
  obtain ⟨g, hg⟩ := (BoundedContinuousFunction.toLp_denseRange ℝ (P.map e) ℝ
    (show (2 : ℝ≥0∞) ≠ ∞ by simp)).exists_dist_lt (hi.toLp F) hε
  refine ⟨g, J (BoundedContinuousFunction.toLp 2 (P.map e) ℝ g), ?_, ?_⟩
  · rwa [← hJ, J.isometry.dist_eq]
  · exact (Lp.coeFn_compMeasurePreserving _ hp).trans (hp.quasiMeasurePreserving.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp 2 (P.map e) ℝ g))

end

/-- Pullback by a measure-preserving map carries local measurable
vectors to the corresponding local measurable vectors. -/
theorem pullback_local {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
    {e : X → Y} (he : MeasurePreserving e P Q) (hlocal : @Measurable X Y mX mY e)
    {f : Lp ℝ 2 Q} (hf : f ∈ lpMeas ℝ ℝ mY 2 Q) :
    Lp.compMeasurePreserving e he f ∈ lpMeas ℝ ℝ mX 2 P := by
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
  refine ⟨hf.mk f ∘ e, hf.stronglyMeasurable_mk.comp_measurable hlocal, ?_⟩
  exact (Lp.coeFn_compMeasurePreserving f he).trans
    (he.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk)

end UniqueCFT.Coupling

end
