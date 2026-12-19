module

public import StressTensor.IsingIII.TTT.Wick.Scalar.KelvinChain

/-! Assemble the Kelvin law of the scalar two-jet, retaining the trace
correction until contraction with a stress polarization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open StressTensor.TwoPoint
open StressTensor.Conservation.Inversion (row row_eq row_radial frame_eq derivative_row
  differentiable_inv differentiable_sq derivative_sq)
open scoped Topology ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ}

private theorem radial_component (hx : x ≠ 0) (g : Point 2 → ℝ) :
    ((kelvin x).w ⬝ᵥ direction (kelvin x) (atPoint g x)) = fderiv ℝ g x x := by
  have hR : (inversionMatrix x).mulVec x = -x := by
    rw [reflection_apply, ← radius_sq_eq_dotProduct,
      div_mul_cancel₀ _ (pow_ne_zero _ (radius_pos_of_ne _ hx).ne'), two_smul]
    abel
  change (-x ⬝ᵥ (inversionMatrix x).mulVec (grad (atPoint g x))) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, StressTensor.TwoPoint.reflection_symm,
    Matrix.mulVec_neg, hR, neg_neg, fderiv_eq_grad]

private theorem kelvin_correction (hx : x ≠ 0) (g : Point 2 → ℝ) :
    correction (kelvin x) (atPoint g x) =
      -2 * sqLength x * fderiv ℝ g x x - sqLength x * g x := by
  rw [correction, radial_component hx]
  simp only [kelvin, neg_dotProduct, dotProduct_neg, neg_neg, ← radius_sq_eq_dotProduct, radius_sq]
  rfl

private theorem row_grad (hx : x ≠ 0) (g : Point 2 → ℝ) (i : Index) :
    fderiv ℝ g x (row x i) = radius x ^ 2 * direction (kelvin x) (atPoint g x) i := by
  rw [row_reflection hx, map_smul, smul_eq_mul, fderiv_transform]
  rfl

private theorem row_hess (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g x) (i j : Index) :
    fderiv ℝ (fderiv ℝ g) x (row x i) (row x j) =
      (radius x ^ 2) ^ 2 * transform (inversionMatrix x) (hess (atPoint g x)) i j := by
  simp only [row_reflection hx, map_smul, smul_apply, smul_eq_mul, fderiv_transform₂ hg]
  ring

/-- The complete scalar two-jet transforms by the Kelvin frame,
including the pure trace correction in the Hessian. -/
theorem atPoint_kelvin (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ᶠ z in 𝓝 x, f (Kelvin.inv z) = radius z * g z) :
    atPoint f (Kelvin.inv x) = radius x • act (kelvin x) (atPoint g x) := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul]
  rcases a with ⟨⟩ | i | ⟨i, j⟩
  · exact he.self_of_nhds
  · change fderiv ℝ f (Kelvin.inv x) (Pi.single i 1) =
      radius x * (radius x ^ 2 * direction (kelvin x) (atPoint g x) i + -x i * g x)
    rw [kelvin_first hx (hg.differentiableAt (by simp)) he, firstKelvin, row_grad hx]
    ring
  · change fderiv ℝ (fun u => fderiv ℝ f u (Pi.single j 1)) (Kelvin.inv x) (Pi.single i 1) =
      radius x * ((radius x ^ 2) ^ 2 * transform (inversionMatrix x) (hess (atPoint g x)) i j +
        3 * radius x ^ 2 * (-x i * direction (kelvin x) (atPoint g x) j +
          -x j * direction (kelvin x) (atPoint g x) i) +
        3 * -x i * -x j * g x + (1 : Tensor) i j * correction (kelvin x) (atPoint g x))
    rw [kelvin_second hx hg he, firstKelvin_row hx hg, row_hess hx hg, row_grad hx, row_grad hx,
      kelvin_correction hx]
    ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
