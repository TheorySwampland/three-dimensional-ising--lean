module

public import UniqueCFT.Geometry.Arc
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The common two-radius test is transported by three invertible
maps. This makes the choice of the auxiliary radius u = R before the
experiment explicit and avoids restriction to a diagonal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Radius

open MeasureTheory Module
open scoped ContDiff

/-- The interior opposite-sign pair (r,R). -/
def inner : Plane ≃ₗ[ℝ] Plane := LinearEquiv.prodComm ℝ ℝ ℝ

/-- The same-sign pair (R+2r,r). -/
def lower : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1 + 2 * p.2, p.2)
  invFun p := (p.1 - 2 * p.2, p.2)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- The exterior pair (R+2r,R) in the final potential. -/
def outer : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1 + 2 * p.2, p.1)
  invFun p := (p.2, (p.1 - p.2) / 2)
  map_add' := by intros; ext <;> simp; ring
  map_smul' := by intros; ext <;> simp; ring
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp; ring

private theorem det_pair (e : Plane ≃ₗ[ℝ] Plane) :
    LinearMap.det (e : Plane →ₗ[ℝ] Plane) =
      (e (1, 0)).1 * (e (0, 1)).2 - (e (0, 1)).1 * (e (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]

theorem det_inner : LinearMap.det (inner : Plane →ₗ[ℝ] Plane) = -1 := by
  rw [det_pair]
  norm_num [inner]

theorem det_lower : LinearMap.det (lower : Plane →ₗ[ℝ] Plane) = 1 := by
  rw [det_pair]
  norm_num [lower]

theorem det_outer : LinearMap.det (outer : Plane →ₗ[ℝ] Plane) = -2 := by
  rw [det_pair]
  norm_num [outer]

/-- Density after switching radius labels, with its absolute Jacobian. -/
def push (e : Plane ≃ₗ[ℝ] Plane) (χ : Plane → ℝ) (p : Plane) : ℝ :=
  |(LinearMap.det (e : Plane →ₗ[ℝ] Plane))⁻¹| * χ (e.symm p)

theorem map_volume (e : Plane ≃ₗ[ℝ] Plane) :
    Measure.map e (volume : Measure Plane) =
      ENNReal.ofReal |(LinearMap.det (e : Plane →ₗ[ℝ] Plane))⁻¹| • (volume : Measure Plane) :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar ((volume : Measure ℝ).prod volume)
    (LinearEquiv.isUnit_det' e).ne_zero

/-- Signed test identity for an arbitrary local reading. -/
theorem change (e : Plane ≃ₗ[ℝ] Plane) (χ f : Plane → ℝ) :
    (∫ p, χ p * f (e p)) = ∫ q, push e χ q * f q := by
  have hm : MeasurableEmbedding e :=
    e.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have h := hm.integral_map (μ := volume) (fun q => χ (e.symm q) * f q)
  rw [map_volume, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h
  simpa only [push, mul_assoc, integral_const_mul, LinearEquiv.symm_apply_apply] using h.symm

/-- Integrability is preserved as well, so a divergent integral is
never needed to justify a test change. -/
theorem integrable (e : Plane ≃ₗ[ℝ] Plane) (χ f : Plane → ℝ) :
    Integrable (fun p => χ p * f (e p)) ↔ Integrable (fun q => push e χ q * f q) := by
  have hm : MeasurableEmbedding e :=
    e.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have h := hm.integrable_map_iff (μ := volume) (g := fun q => χ (e.symm q) * f q)
  have hp := abs_pos.mpr (inv_ne_zero (LinearEquiv.isUnit_det' e).ne_zero)
  rw [map_volume, integrable_smul_measure (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top] at h
  simp only [push, mul_assoc]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne')]
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h.symm

/-- In particular, the pushforward of a probability density has the same mass. -/
theorem mass (e : Plane ≃ₗ[ℝ] Plane) (χ : Plane → ℝ) :
    (∫ q, push e χ q) = ∫ p, χ p := by
  simpa using (change e χ (fun _ => 1)).symm

theorem smooth (e : Plane ≃ₗ[ℝ] Plane) {χ : Plane → ℝ} (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (push e χ) :=
  contDiff_const.mul (h.comp e.symm.toContinuousLinearEquiv.contDiff)

theorem compact (e : Plane ≃ₗ[ℝ] Plane) {χ : Plane → ℝ} (h : HasCompactSupport χ) :
    HasCompactSupport (push e χ) :=
  (h.comp_homeomorph e.symm.toContinuousLinearEquiv.toHomeomorph).mul_left

theorem support (e : Plane ≃ₗ[ℝ] Plane) (χ : Plane → ℝ) :
    tsupport (push e χ) ⊆ e.symm ⁻¹' tsupport χ := by
  let w := e.symm.toContinuousLinearEquiv.toHomeomorph
  have h : tsupport (push e χ) ⊆ tsupport (χ ∘ w) :=
    tsupport_mul_subset_right (f := fun _ => |(LinearMap.det (e : Plane →ₗ[ℝ] Plane))⁻¹|)
      (g := χ ∘ w)
  rw [tsupport_comp_eq_preimage] at h
  exact h

end UniqueCFT.Geometry.Radius
end
