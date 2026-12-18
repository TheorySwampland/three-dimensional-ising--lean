module

public import StressTensor.Primary.Cocycle.Geometry
import StressTensor.Conservation.Inversion.Chain

/-! Differentiate the finite chart identity on its open domain. Comparing
the two differentials identifies all three reflection factors exactly,
including their order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open Filter Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation.Inversion (radial_inverse derivative_sq differentiable_sq
  differentiable_inv)
open scoped Topology

variable {b z : Point 2}

theorem inv_differential (hz : z ≠ 0) (v : Point 2) :
    fderiv ℝ Kelvin.inv z v = (sqLength z)⁻¹ • (inversionMatrix z).mulVec v := by
  have h := congrArg (fun f : Point 2 → Point 2 => fderiv ℝ f z) (funext radial_inverse)
  change fderiv ℝ (fun u => sqLength u • Kelvin.inv u) z = fderiv ℝ id z at h
  rw [fderiv_fun_smul (differentiable_sq z) (differentiable_inv hz), fderiv_id] at h
  have hd := DFunLike.congr_fun h v
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    derivative_sq, ContinuousLinearMap.id_apply] at hd
  apply smul_right_injective (Point 2) (sqLength_pos hz).ne'
  dsimp only
  rw [smul_inv_smul₀ (sqLength_pos hz).ne', reflection_apply, radius_sq, eq_sub_iff_add_eq]
  rw [Kelvin.inv, radius_sq, smul_smul] at hd
  rw [show (2 / sqLength z) * (z ⬝ᵥ v) = (2 * (z ⬝ᵥ v)) * (sqLength z)⁻¹ by ring]
  exact hd

private def linear (b : Point 2) : Point 2 →L[ℝ] Point 2 :=
  sqLength b • LinearMap.toContinuousLinearMap (inversionMatrix b).toLin'

private theorem chart_derivative (b : Point 2) (hz : z ≠ 0) :
    HasFDerivAt (chart b) ((linear b).comp (fderiv ℝ Kelvin.inv z)) z :=
  ((linear b).hasFDerivAt.comp z (differentiable_inv hz).hasFDerivAt).add_const b

private theorem chain (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) (v : Point 2) :
    fderiv ℝ Kelvin.inv (chart b z)
        (sqLength b • (inversionMatrix b).mulVec (fderiv ℝ Kelvin.inv z v)) =
      fderiv ℝ Kelvin.inv (z - b) v := by
  have hl := ((differentiable_inv (chart_ne hb hzb)).hasFDerivAt.comp z
    (chart_derivative b hz)).sub_const (Kelvin.inv b)
  have hr := (differentiable_inv (sub_ne_zero.mpr hzb)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const b)
  have he : (fun u => Kelvin.inv (chart b u) - Kelvin.inv b) =ᶠ[𝓝 z]
      (fun u => Kelvin.inv (u - b)) := by
    filter_upwards [eventually_ne_nhds hz, eventually_ne_nhds hzb] with u hu hub
    exact shift_position hb hu hub
  exact DFunLike.congr_fun ((hl.congr_of_eventuallyEq he.symm).unique hr) v

private theorem chain_scale (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) :
    (sqLength (chart b z))⁻¹ * sqLength b * (sqLength z)⁻¹ = (sqLength (z - b))⁻¹ := by
  have hn := radius_pos_of_ne _ hz
  have hp := radius_pos_of_ne _ hb
  have hd := radius_pos_of_ne _ (sub_ne_zero.mpr hzb)
  simp only [← radius_sq, chart_radius hb hz hzb]
  field_simp

theorem chain_matrix (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) :
    inversionMatrix (chart b z) * inversionMatrix b * inversionMatrix z =
      inversionMatrix (z - b) := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  have h := chain hb hz hzb v
  rw [inv_differential (chart_ne hb hzb), inv_differential hz, inv_differential (sub_ne_zero.mpr hzb),
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul,
    chain_scale hb hz hzb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc]
  exact smul_right_injective (Point 2) (inv_ne_zero (sqLength_pos (sub_ne_zero.mpr hzb)).ne') h

theorem shift_polarization (hb : b ≠ 0) (hz : z ≠ 0) (hzb : z ≠ b) (A : Tensor) :
    transform (inversionMatrix (chart b z))
      (transform (inversionMatrix b) (transform (inversionMatrix z) A)) =
      transform (inversionMatrix (z - b)) A := by
  rw [transform_comp, transform_comp, chain_matrix hb hz hzb]

end StressTensor.Primary.Cocycle
end
