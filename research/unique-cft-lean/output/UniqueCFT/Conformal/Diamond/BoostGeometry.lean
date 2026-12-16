module

public import UniqueCFT.Conformal.Diamond.Motion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Both standard boosts preserve the spacetime volume and the metric
used by the Wightman axioms. Their inverse is obtained by changing the
rapidity sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski MeasureTheory Matrix

/-- Standard positive boost in the selected coordinate plane. -/
def boostMatrix (j : Fin 2) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if j = 0 then
    !![Real.cosh t, Real.sinh t, 0; Real.sinh t, Real.cosh t, 0; 0, 0, 1]
  else
    !![Real.cosh t, 0, Real.sinh t; 0, 1, 0; Real.sinh t, 0, Real.cosh t]

theorem boostMatrix_det (j : Fin 2) (t : ℝ) : (boostMatrix j t).det = 1 := by
  fin_cases j <;> simp [boostMatrix, det_fin_three] <;>
    nlinarith [Real.cosh_sq_sub_sinh_sq t]

theorem boostMatrix_adjoint (j : Fin 2) (t : ℝ) :
    metricAdjoint (boostMatrix j t) = boostMatrix j (-t) := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [boostMatrix, metricAdjoint, metric, mul_apply, Fin.sum_univ_succ]

theorem boostMatrix_inverse (j : Fin 2) (t : ℝ) :
    boostMatrix j (-t) * boostMatrix j t = 1 := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [boostMatrix, mul_apply, Fin.sum_univ_succ] <;>
    nlinarith [Real.cosh_sq_sub_sinh_sq t]

theorem boostMatrix_proper (j : Fin 2) (t : ℝ) :
    IsProperOrthochronous (boostMatrix j t) := by
  refine ⟨⟨?_, boostMatrix_det j t⟩, ?_⟩
  · have hm : metric ℝ 2 * metric ℝ 2 = 1 := by
      ext i k
      fin_cases i <;> fin_cases k <;> norm_num [metric, mul_apply, Fin.sum_univ_succ]
    have h := congrArg (metric ℝ 2 * ·) (boostMatrix_inverse j t)
    rw [← boostMatrix_adjoint, metricAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hm, one_mul, mul_one] at h
    exact h
  · fin_cases j <;> simp [boostMatrix]

theorem boostMatrix_apply (j : Fin 2) (t : ℝ) (x : Point 2) :
    boostMatrix j t *ᵥ x = (boost j).act (t,x) := by
  funext i
  simp only [boost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, space, Pi.single_apply]
  fin_cases j <;> fin_cases i <;>
    norm_num [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ, time] <;> ring

/-- Bundled spacetime boost. -/
def boostEquiv (j : Fin 2) (t : ℝ) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { (boostMatrix j t).toLin' with
      invFun := (boostMatrix j (-t)).toLin'
      left_inv := fun x => by
        change boostMatrix j (-t) *ᵥ (boostMatrix j t *ᵥ x) = _
        rw [mulVec_mulVec, boostMatrix_inverse, one_mulVec]
      right_inv := fun x => by
        change boostMatrix j t *ᵥ (boostMatrix j (-t) *ᵥ x) = _
        rw [mulVec_mulVec, show boostMatrix j t * boostMatrix j (-t) = 1 by
          simpa only [neg_neg] using boostMatrix_inverse j (-t), one_mulVec] }

theorem boostEquiv_apply (j : Fin 2) (t : ℝ) (x : Point 2) :
    boostEquiv j t x = (boost j).act (t,x) := boostMatrix_apply j t x

theorem boost_preserving (j : Fin 2) (t : ℝ) :
    MeasurePreserving (boostEquiv j t) volume volume := by
  refine ⟨(boostEquiv j t).continuous.measurable, ?_⟩
  have he := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (show (boostMatrix j t).det ≠ 0 by rw [boostMatrix_det]; exact one_ne_zero)
  rw [boostMatrix_det, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at he
  exact he

end UniqueCFT.Diamond
end
