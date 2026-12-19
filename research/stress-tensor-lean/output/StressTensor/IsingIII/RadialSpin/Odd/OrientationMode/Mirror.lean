module

public import StressTensor.TwoPoint.Geometry
public import UniqueCFT.Conformal.Radial.MirrorPrimary

/-! The transformation law with a central inversion splits into the two
ordinary reflection characters. This uses only involutivity, without
a radial energy or a condition on spin reversal. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (W : Tensor →ₗ[ℝ] Space μ)
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = invert hμ (reflect hμ w (W A)))

include hr

private theorem reverse_mirror (w : Point 2) (hw : w ≠ 0) (A : Tensor) :
    reflect hμ w (invert hμ (W A)) = W (transform (householder w) A) := by
  have he := TwoPoint.transform_cancel (householder_orthogonal w) A
  rw [show (householder w).transpose = householder w by
    simp only [householder, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec]] at he
  have h := hr w hw (transform (householder w) A)
  rw [he] at h
  rw [h, invert_twice, reflect_twice]

theorem signed_mirror_add (w : Point 2) (hw : w ≠ 0) (A : Tensor) :
    (W + (invert hμ).toLinearMap.comp W) (transform (householder w) A) =
      (1 : ℝ) • reflect hμ w ((W + (invert hμ).toLinearMap.comp W) A) := by
  change W _ + invert hμ (W _) = (1 : ℝ) • reflect hμ w (W A + invert hμ (W A))
  rw [one_smul, map_add, reverse_mirror hμ W hr w hw, hr w hw, invert_twice, add_comm]

theorem signed_mirror_sub (w : Point 2) (hw : w ≠ 0) (A : Tensor) :
    (W - (invert hμ).toLinearMap.comp W) (transform (householder w) A) =
      (-1 : ℝ) • reflect hμ w ((W - (invert hμ).toLinearMap.comp W) A) := by
  change W _ - invert hμ (W _) = (-1 : ℝ) • reflect hμ w (W A - invert hμ (W A))
  refine Eq.trans ?_ (neg_one_smul ℝ (reflect hμ w (W A - invert hμ (W A)))).symm
  rw [map_sub, neg_sub, reverse_mirror hμ W hr w hw, hr w hw, invert_twice]

end StressTensor.IsingIII.RadialSpin.Odd
end
