module

public import UniqueCFT.Conformal.Deformation.PatchMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-! The physical patch and the scaled patch have the same L² inner
products after multiplication of each factor by the square root of the
Jacobian. A physical window is handled by zero extension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Set Metric MeasureTheory

variable {r w : ℝ} {x₀ : Point 2}

theorem patchRegion_image (hr : 0 < r) (w : ℝ) (x₀ : Point 2) :
    (fun x => x₀ + r • x) '' patchRegion w r = ball x₀ (2 * w) := by
  have he (x : Point 2) : x ∈ patchRegion w r ↔ x₀ + r • x ∈ ball x₀ (2 * w) := by
    rw [patchRegion, mem_ball, mem_ball, dist_zero_right, dist_eq_norm,
      norm_from_scaled hr, lt_div_iff₀' hr]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (he y).mp hy
  · intro hx
    have h : x₀ + r • (r⁻¹ • (x - x₀)) = x := by
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    exact ⟨_, (he _).mpr (h.symm ▸ hx), h⟩

private theorem abs_det_patchScale (hr : 0 < r) :
    |(r • ContinuousLinearMap.id ℝ (Point 2)).det| = r ^ 3 := by
  change |LinearMap.det (r • (LinearMap.id : Point 2 →ₗ[ℝ] Point 2))| = _
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hr _)]
  simp

/-- A chart ambient measure can already be restricted before the
physical patch is cut out. Both cuts are retained. -/
theorem patch_integral_scaled (hr : 0 < r) {T : Set (Point 2)} (hT : MeasurableSet T)
    {ρ : Measure (Point 2)} (hρ : ρ = volume.restrict T) {f : Point 2 → ℝ}
    (hi : Integrable f (ρ.restrict (ball x₀ (2 * w)))) :
    Integrable (fun x => r ^ 3 * T.indicator f (x₀ + r • x))
      (volume.restrict (patchRegion w r)) ∧
    (∫ x in patchRegion w r, r ^ 3 * T.indicator f (x₀ + r • x)) =
      ∫ x in ball x₀ (2 * w), f x ∂ρ := by
  let A : Point 2 → Point 2 := fun x => x₀ + r • x
  let dA := fun _ : Point 2 => r • ContinuousLinearMap.id ℝ (Point 2)
  have hd : ∀ x ∈ patchRegion w r, HasFDerivWithinAt A (dA x) (patchRegion w r) x :=
    fun x _ => (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).const_add x₀).hasFDerivWithinAt
  have hj : InjOn A (patchRegion w r) := fun _ _ _ _ he =>
    (smul_right_injective (Point 2) hr.ne') (add_left_cancel he)
  have hm := measurableSet_patchRegion w r
  have hA : A '' patchRegion w r = ball x₀ (2 * w) := patchRegion_image hr w x₀
  have hf : IntegrableOn (T.indicator f) (A '' patchRegion w r) volume := by
    rw [hA, IntegrableOn, integrable_indicator_iff hT, IntegrableOn,
      Measure.restrict_comm hT, ← hρ]
    exact hi
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd hj _).mp hf
    simpa only [IntegrableOn, dA, A, abs_det_patchScale hr, smul_eq_mul] using h
  · have h := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hj (T.indicator f)
    rw [hA, integral_indicator hT, Measure.restrict_comm hT, ← hρ] at h
    simpa only [dA, A, abs_det_patchScale hr, smul_eq_mul] using h.symm

end UniqueCFT.Observation.Deformation
end
