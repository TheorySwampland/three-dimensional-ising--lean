module

public import UniqueCFT.Selection.PotentialPrimitive
public import Mathlib.MeasureTheory.Integral.Prod

/-! A one-sided majorant suffices to integrate signed first variations.
The mass of the complementary nonnegative function is determined by
the two endpoint readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Set Filter

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} [SFinite μ] [SFinite ν]
    {A B : Ω → ℝ} {G U : Ω → X → ℝ}

theorem primitive_integrable (ha : Integrable A μ) (hb : Integrable B μ)
    (hm : Measurable (Function.uncurry G))
    (hu : Integrable (Function.uncurry U) (μ.prod ν))
    (hs : ∀ᵐ w ∂μ, Integrable (G w) ν ∧ B w - A w = ∫ x, G w x ∂ν ∧
      ∀ᵐ x ∂ν, G w x ≤ U w x) :
    Integrable (Function.uncurry G) (μ.prod ν) := by
  have hi : Integrable (Function.uncurry U - Function.uncurry G) (μ.prod ν) := by
    apply (integrable_prod_iff (hu.aestronglyMeasurable.sub hm.aestronglyMeasurable)).mpr
    constructor
    · filter_upwards [hu.prod_right_ae,hs] with w hw hg
      exact hw.sub hg.1
    apply (hu.integral_prod_left.sub (hb.sub ha)).congr
    filter_upwards [hu.prod_right_ae,hs] with w hw hg
    simp only [Pi.sub_apply,Function.uncurry,hg.2.1]
    rw [← integral_sub (f := U w) (g := G w) hw hg.1]
    apply integral_congr_ae
    filter_upwards [hg.2.2] with x hx
    exact (Real.norm_of_nonneg (sub_nonneg.mpr hx)).symm
  simpa only [sub_sub_cancel] using hu.sub hi

theorem primitive_integral (ha : Integrable A μ) (hb : Integrable B μ)
    (hm : Measurable (Function.uncurry G))
    (hu : Integrable (Function.uncurry U) (μ.prod ν))
    (hs : ∀ᵐ w ∂μ, Integrable (G w) ν ∧ B w - A w = ∫ x, G w x ∂ν ∧
      ∀ᵐ x ∂ν, G w x ≤ U w x) :
    Integrable (fun x => ∫ w, G w x ∂μ) ν ∧
    (∫ w, B w ∂μ) - (∫ w, A w ∂μ) = ∫ x, ∫ w, G w x ∂μ ∂ν := by
  have hi := primitive_integrable ha hb hm hu hs
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_sub hb ha,←integral_integral_swap hi]
  exact integral_congr_ae (hs.mono fun _ hx => hx.2.1)

end UniqueCFT.Selection
end
