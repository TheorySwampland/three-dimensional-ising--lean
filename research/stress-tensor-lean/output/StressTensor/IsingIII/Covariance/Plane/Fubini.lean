module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Affine.Rotated.Stable
import NonzeroQFT.EuclideanPullback
import Mathlib.MeasureTheory.Integral.Prod

/-! Slicing three-dimensional volume along the first coordinate and
changing the orthogonal frame of the integral. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Plane

open Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)

/-- Split off the first coordinate and integrate each plane with its
usual product Lebesgue measure. -/
theorem integral_slices {f : Point 2 → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ t : ℝ, ∫ p : ℝ × ℝ, f ![t, p.1, p.2] := by
  have hs := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
  have hi := hs.integrable_comp_of_integrable hf
  refine (hs.integral_comp' f).symm.trans ((integral_prod _ hi).trans ?_)
  refine integral_congr_ae (.of_forall fun t => ?_)
  have he := (volume_preserving_finTwoArrow ℝ).symm
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  exact (he.integral_comp' (fun z : Fin 2 → ℝ => f (Fin.cons t z))).symm

/-- An orthogonal frame change preserves the full volume integral. -/
theorem integral_rotate {Q : Tensor} (hQ : Q.transpose * Q = 1) (f : Point 2 → ℝ) :
    (∫ x, f (Q *ᵥ x)) = ∫ x, f x :=
  (Affine.Rotated.matrix_preserving hQ).integral_comp
    (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding f

/-- Integrability also transfers to the rotated frame. -/
theorem integrable_rotate {Q : Tensor} (hQ : Q.transpose * Q = 1)
    {f : Point 2 → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => f (Q *ᵥ x)) volume :=
  (Affine.Rotated.matrix_preserving hQ).integrable_comp_of_integrable hf

end StressTensor.IsingIII.Covariance.Plane
