module

public import UniqueCFT.Conformal.VariationSupport
import UniqueCFT.Conformal.ConverseGeometry

/-! Conjugation of the transported test by dilations. The field dimension
fixes a compensating amplitude, so the law of the observation is unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {Δ r : ℝ} {μ : FieldLaw} {f : RealTest}

/-- A dilation normalized to preserve the law of a single smearing. -/
def normalizedDilation (Δ r : ℝ) (hr : 0 < r) (f : RealTest) : RealTest :=
  (r ^ (Δ - 3))⁻¹ • dilateTest r hr f

theorem normalizedDilation_apply (hr : 0 < r) (Δ : ℝ) (f : RealTest) (y : Point 2) :
    normalizedDilation Δ r hr f y = (r ^ (Δ - 3))⁻¹ * f (r • y) := rfl

theorem fieldCosine_normalizedDilation (hs : IsScaleCovariant μ Δ)
    (hr : 0 < r) (f : RealTest) :
    fieldCosine μ (normalizedDilation Δ r hr f) = fieldCosine μ f := by
  let a := r ^ (Δ - 3)
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h₁ : Continuous (fun ω : TemperedField => fun _ : Fin 1 => ω (dilateTest r hr f)) :=
    continuous_pi fun _ => continuous_eval_const _
  have h₂ : Continuous (fun ω : TemperedField => fun _ : Fin 1 => a * ω f) :=
    continuous_pi fun _ => continuous_const.mul (continuous_eval_const _)
  have hc : Continuous (fun x : Fin 1 → ℝ => Real.cos (a⁻¹ * x 0)) := by fun_prop
  have hx := congrArg (fun ρ : Measure (Fin 1 → ℝ) => ∫ x, Real.cos (a⁻¹ * x 0) ∂ρ)
    (hs r hr 1 (fun _ => f))
  rw [integral_map h₁.measurable.aemeasurable hc.measurable.aestronglyMeasurable,
    integral_map h₂.measurable.aemeasurable hc.measurable.aestronglyMeasurable] at hx
  simpa only [fieldCosine_eq_integral, normalizedDilation, map_smul, smul_eq_mul,
    inv_mul_cancel_left₀ ha] using hx

theorem compact_normalizedDilation (Δ : ℝ) (hr : 0 < r)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (normalizedDilation Δ r hr f : Point 2 → ℝ) := by
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  exact (hf.comp_homeomorph e.toHomeomorph).smul_left (f := fun _ => (r ^ (Δ - 3))⁻¹)

/-- Every compact test can be placed in any specified neighborhood of
the origin by changing only the dilation and its compensating amplitude. -/
theorem exists_normalizedDilation_subset (Δ : ℝ) (hf : HasCompactSupport (f : Point 2 → ℝ))
    {U : Set (Point 2)} (hU : U ∈ 𝓝 (0 : Point 2)) :
    ∃ (r : ℝ) (hr : 0 < r), tsupport (normalizedDilation Δ r hr f : Point 2 → ℝ) ⊆ U := by
  have hu : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ tsupport (f : Point 2 → ℝ), s • y ∈ U := by
    apply eventually_on_compact_fiber hf
    intro y _
    have hc : Continuous (fun z : ℝ × Point 2 => z.1 • z.2) := by fun_prop
    exact (hc.tendsto (0, y)).eventually (by simpa using hU)
  have hv : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ∀ y ∈ tsupport (f : Point 2 → ℝ), s • y ∈ U :=
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (hu.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s, hs, hs'⟩ := hv.exists
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  let e : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))
  have he := tsupport_smul_subset_right (fun _ => ((s⁻¹) ^ (Δ - 3))⁻¹)
    ((f : Point 2 → ℝ) ∘ e.toHomeomorph)
  rw [tsupport_comp_eq_preimage] at he
  intro y hy
  simpa only [smul_inv_smul₀ hs.ne'] using hs' (s⁻¹ • y) (he hy)

/-- Time parameters scale inversely to the change of test coordinates. -/
theorem timePullbackValue_normalizedDilation (Δ : ℝ) (hr : 0 < r)
    (f : RealTest) (t : ℝ) (y : Point 2) :
    timePullbackValue Δ (normalizedDilation Δ r hr f) t y =
      (r ^ (Δ - 3))⁻¹ * timePullbackValue Δ f (t / r) (r • y) := by
  have ht : -t • Pi.single 0 (1 : ℝ) =
      r • (-(t / r) • Pi.single 0 (1 : ℝ) : Point 2) := by
    rw [smul_smul, mul_neg, mul_div_cancel₀ _ hr.ne']
  simp only [timePullbackValue, ht, specialDenom_dilate, normalizedDilation_apply,
    specialMap_dilate hr.ne', smul_inv_smul₀ hr.ne']
  split <;> simp only [mul_zero, mul_assoc]

/-- Pullback intertwines dilations near zero, where both Schwartz
representatives agree with their explicit formulas. -/
theorem eventually_timePullback_normalizedDilation (Δ : ℝ) (hr : 0 < r)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), timePullback Δ (normalizedDilation Δ r hr f) t =
      normalizedDilation Δ r hr (timePullback Δ f (t / r)) := by
  have ht : Tendsto (fun t : ℝ => t / r) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).div_const r
  filter_upwards [eventually_timePullback_apply Δ (compact_normalizedDilation Δ hr hf),
    ht.eventually (eventually_timePullback_apply Δ hf)] with t hu hv
  ext y
  rw [hu, normalizedDilation_apply, hv, timePullbackValue_normalizedDilation]

end UniqueCFT
end
