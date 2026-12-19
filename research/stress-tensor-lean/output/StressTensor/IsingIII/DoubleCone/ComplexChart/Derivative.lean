module

public import StressTensor.IsingIII.DoubleCone.ComplexChart.Smooth

/-! Differentiate the three complex components on arbitrary affine lines.
Comparing these directional derivatives with the Fréchet derivative
identifies the normalized frame away from the denominator divisor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.ComplexChart

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime.Tube

open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {z : PointC}

private theorem line_coord (z v : PointC) (i : Fin 3) :
    HasDerivAt (fun t : ℂ => (z + t • v) i) (v i) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (z i)

private theorem denom_deriv (z v : PointC) :
    HasDerivAt (fun t : ℂ => dC (z + t • v))
      (2 * ((z 1 - 1) * v 1 + z 2 * v 2 - z 0 * v 0)) 0 := by
  refine (((((line_coord z v 1).const_sub 1).fun_pow 2).fun_add
    ((line_coord z v 2).fun_pow 2)).fun_sub ((line_coord z v 0).fun_pow 2)).congr_deriv ?_
  norm_num
  ring

/-- Along any complex line through a regular point, the velocity is the
corresponding column combination of the scaled frame. -/
theorem line_gC (hd : dC z ≠ 0) (v : PointC) :
    HasDerivAt (fun t : ℂ => gC (z + t • v)) (scaleC z • (LC z).mulVec v) 0 := by
  have hn : dC (z + (0 : ℂ) • v) ≠ 0 := by simpa using hd
  have hf := denom_deriv z v
  have h₀ := ((line_coord z v 0).const_mul 2).fun_div hf hn
  have h₁ := (((((line_coord z v 0).fun_pow 2).const_add 1).fun_sub
    ((line_coord z v 1).fun_pow 2)).fun_sub ((line_coord z v 2).fun_pow 2)).fun_div hf hn
  have h₂ := ((line_coord z v 2).const_mul 2).fun_div hf hn
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · refine h₀.congr_deriv ?_
    norm_num [scaleC, LC, mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring
  · refine h₁.congr_deriv ?_
    norm_num [scaleC, LC, mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    unfold dC
    ring
  · refine h₂.congr_deriv ?_
    norm_num [scaleC, LC, mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
    ring

theorem fderiv_gC_apply (hd : dC z ≠ 0) (v : PointC) :
    fderiv ℂ gC z v = scaleC z • (LC z).mulVec v := by
  have hl : HasDerivAt (fun t : ℂ => z + t • v) v 0 := hasDerivAt_pi.mpr (line_coord z v)
  have hg : HasFDerivAt gC (fderiv ℂ gC z) (z + (0 : ℂ) • v) := by
    simpa using ((contDiffAt_gC hd).differentiableAt (by simp)).hasFDerivAt
  have he : HasDerivAt (fun t : ℂ => gC (z + t • v)) (fderiv ℂ gC z v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℂ => z + t • v) (f' := v)
      (l := gC) (l' := fderiv ℂ gC z) 0 hg hl
  exact he.unique (line_gC hd v)

theorem deriv_gC (hd : dC z ≠ 0) :
    HasFDerivAt gC (scaleC z • (LC z).toLin'.toContinuousLinearMap) z := by
  exact ((contDiffAt_gC hd).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext (fderiv_gC_apply hd))

end StressTensor.IsingIII.DoubleCone.ComplexChart
end
