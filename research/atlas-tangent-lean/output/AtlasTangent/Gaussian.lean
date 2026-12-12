module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Magnetization
public import SchwartzNuclear.HermiteTensorProduct

/-! The variance probe prescribed in the two Atlas statements. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open GaussianField

/-- Pull the zeroth Hermite tensor back to the cubic coordinates, scaling its
arguments by √2 and dividing by its value at the origin. -/
def gaussianTest : RealTest :=
  let t : Point 2 ≃L[ℝ] Point 2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt 2) (by positivity))
  (hermiteFunctionNormConst 0 ^ 3)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (t.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm) (schwartzHermiteBasisNd 3 0)

theorem gaussianTest_apply (x : Point 2) :
    gaussianTest x = Real.exp (-(∑ i, (x i) ^ 2)) := by
  have h (y : ℝ) : hermiteFunction 0 (Real.sqrt 2 * y) =
      hermiteFunctionNormConst 0 * Real.exp (-(y ^ 2)) := by
    have he : -((Real.sqrt 2 * y) ^ 2) / 2 = -(y ^ 2) := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]
      ring
    simp [hermiteFunction, Polynomial.hermite_zero, he]
  have hc : 0 < hermiteFunctionNormConst 0 := by
    unfold hermiteFunctionNormConst
    positivity
  change (hermiteFunctionNormConst 0 ^ 3)⁻¹ *
    (∏ i : Fin 3, hermiteFunction 0 (Real.sqrt 2 * x i)) = _
  simp only [h, Finset.prod_mul_distrib, Fin.prod_const, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 3 hc.ne')]

/-- The fixed positive test used to choose the field units. -/
def gaussianProbe : NormalizationProbe where
  test := gaussianTest
  nonnegative x := (gaussianTest_apply x).symm ▸ (Real.exp_pos _).le
  nonzero := by
    intro hz
    have h := gaussianTest_apply 0
    simp [hz] at h

theorem gaussianProbe_apply (x : Point 2) :
    gaussianProbe.test x = Real.exp (-(∑ i, (x i) ^ 2)) := gaussianTest_apply x

end AtlasTangent
end
