module

public import UniqueCFT.Observation.MaskSpace

/-! Local signals as vectors in the full observation space. Extension
by zero is isometric and commutes with every measurable mask. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {D S : Set X} {μ : Measure X}

/-- The representative of a zero extension in the ambient L² space. -/
def extendedVector (hD : MeasurableSet D) (u : Lp ℝ 2 (μ.restrict D)) : Lp ℝ 2 μ :=
  ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp u)).toLp _

private theorem extendedVector_ae (hD : MeasurableSet D) (u : Lp ℝ 2 (μ.restrict D)) :
    ⇑(extendedVector hD u) =ᵐ[μ] D.indicator u :=
  ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp u)).coeFn_toLp

/-- Zero extension of a signal on a restricted volume measure. -/
def extendSignal (μ : Measure X) (hD : MeasurableSet D) :
    Lp ℝ 2 (μ.restrict D) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := extendedVector hD
  map_add' f g := by
    apply Lp.ext
    have ha := (ae_eq_restrict_iff_indicator_ae_eq hD).mp (Lp.coeFn_add f g)
    filter_upwards [ha, extendedVector_ae hD (f + g), extendedVector_ae hD f,
      extendedVector_ae hD g, Lp.coeFn_add (extendedVector hD f) (extendedVector hD g)]
      with x ha' hz hf hg he'
    rw [he', Pi.add_apply, hz, hf, hg, ha']
    by_cases hx : x ∈ D <;> simp [hx]
  map_smul' c f := by
    apply Lp.ext
    have ha := (ae_eq_restrict_iff_indicator_ae_eq hD).mp (Lp.coeFn_smul c f)
    filter_upwards [ha, extendedVector_ae hD (c • f), extendedVector_ae hD f,
      Lp.coeFn_smul c (extendedVector hD f)] with x hx hz hf he'
    rw [RingHom.id_apply, he', Pi.smul_apply, hz, hf, hx]
    by_cases hs : x ∈ D <;> simp [hs]
  norm_map' f := by
    change ‖extendedVector hD f‖ = ‖f‖
    rw [extendedVector, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet, Lp.norm_def]

theorem extendSignal_ae (hD : MeasurableSet D) (f : Lp ℝ 2 (μ.restrict D)) :
    ⇑(extendSignal μ hD f) =ᵐ[μ] D.indicator f :=
  ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (Lp.memLp f)).coeFn_toLp

theorem extendSignal_restrict (hD : MeasurableSet D) (f : Lp ℝ 2 (μ.restrict D)) :
    ⇑(extendSignal μ hD f) =ᵐ[μ.restrict D] ⇑f :=
  Filter.EventuallyEq.trans (ae_restrict_of_ae (extendSignal_ae hD f))
    (indicator_ae_eq_restrict hD.nullMeasurableSet)

/-- A literal profile extends to the same vector no matter which
representative was selected in the local L² quotient. -/
theorem extendSignal_toLp (hD : MeasurableSet D) {f : X → ℝ}
    (hf : MemLp f 2 (μ.restrict D)) :
    extendSignal μ hD (hf.toLp f) =
      ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hf).toLp _ := by
  apply Lp.ext
  exact (extendSignal_ae hD _).trans
    (((ae_eq_restrict_iff_indicator_ae_eq hD).mp hf.coeFn_toLp).trans
      ((memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hf).coeFn_toLp.symm)

theorem extendSignal_projection (hD : MeasurableSet D) (hS : MeasurableSet S)
    (f : Lp ℝ 2 (μ.restrict D)) :
    extendSignal μ hD (maskProjection _ hS f) = maskProjection μ hS (extendSignal μ hD f) := by
  apply Lp.ext
  have hp := (ae_eq_restrict_iff_indicator_ae_eq hD).mp (maskProjection_apply hS f)
  filter_upwards [extendSignal_ae hD (maskProjection _ hS f), hp, extendSignal_ae hD f,
    maskProjection_apply hS (extendSignal μ hD f)] with x he ht hf hg
  rw [he, ht, hg]
  by_cases hx : x ∈ D <;> by_cases hs : x ∈ S <;> simp [hf, hx, hs]

theorem extendSignal_switch (hD : MeasurableSet D) (hS : MeasurableSet S)
    (f g : Lp ℝ 2 (μ.restrict D)) :
    extendSignal μ hD (switchInput S f g) =
      switchInput S (extendSignal μ hD f) (extendSignal μ hD g) := by
  simp only [switchInput_projection hS, map_add, map_sub, extendSignal_projection]

end UniqueCFT.Observation
end
