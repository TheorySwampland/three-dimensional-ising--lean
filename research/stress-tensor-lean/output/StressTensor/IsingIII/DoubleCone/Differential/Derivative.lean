module

public import StressTensor.IsingIII.DoubleCone.Differential.Frame

/-! The chart is an affine translation of a scalar multiple of the
reflected displacement. Differentiating that factorization yields the
Lorentzian frame. Conjugating by spatial reflection gives the inverse. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff Matrix.Norms.Elementwise

variable {z : Point 2}

open Differential Filter
open scoped Topology

private def spatial : Point 2 →L[ℝ] Point 2 := reflection.toLin'.toContinuousLinearMap

private theorem spatial_apply (v : Point 2) : spatial v = rho v :=
  Differential.reflection_apply v

private theorem shift_eq (z : Point 2) : offset z = z - ![0, 1, 0] := by
  funext i
  fin_cases i <;> simp [offset]

private theorem factorization (hz : d z ≠ 0) :
    g z = scale z • spatial (offset z) - ![0, 1, 0] := by
  rw [spatial_apply]
  funext i
  fin_cases i <;> norm_num [g, scale, offset, rho] <;> field_simp
  unfold d
  ring

private theorem line_deriv (z v : Point 2) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z

private theorem denom_line (z v : Point 2) :
    HasDerivAt (fun t : ℝ => d (z + t • v)) (2 * (dual z ⬝ᵥ v)) 0 := by
  have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (z + t • v) i) (v i) 0 := by
    simpa only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (z i)
  refine ((((hc 1).const_sub 1).fun_pow 2).fun_add ((hc 2).fun_pow 2) |>.fun_sub
    ((hc 0).fun_pow 2)).congr_deriv ?_
  rw [dotProduct, Fin.sum_univ_three]
  norm_num [dual, offset]
  ring

private theorem scale_line (hz : 0 < d z) (v : Point 2) :
    HasDerivAt (fun t : ℝ => scale (z + t • v))
      (scale z * (-scale z * (dual z ⬝ᵥ v))) 0 := by
  refine ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div (denom_line z v)
    (by simpa using hz.ne')).congr_deriv ?_
  simp only [scale, zero_smul, add_zero]
  field_simp
  ring

private theorem frame_action (z v : Point 2) :
    (L z).mulVec v = spatial v + (-scale z * (dual z ⬝ᵥ v)) • spatial (offset z) := by
  have he : (vecMulVec ((-scale z) • offset z) (dual z)).mulVec v =
      (-scale z * (dual z ⬝ᵥ v)) • offset z := by
    rw [vecMulVec_mulVec]
    funext i
    simp only [Pi.smul_apply, op_smul_eq_mul, smul_eq_mul]
    ring
  rw [normalized, ← mulVec_mulVec, add_mulVec, one_mulVec, he, mulVec_add, mulVec_smul]
  rfl

private theorem g_line (hz : 0 < d z) (v : Point 2) :
    HasDerivAt (fun t : ℝ => g (z + t • v)) (scale z • (L z).mulVec v) 0 := by
  have h₀ : HasDerivAt (fun t : ℝ => offset (z + t • v)) v 0 := by
    simp only [shift_eq]
    exact (line_deriv z v).sub_const _
  have h₁ := spatial.hasFDerivAt.comp_hasDerivAt 0 h₀
  have h₂ := ((scale_line hz v).fun_smul h₁).sub_const (![0, 1, 0] : Point 2)
  refine (h₂.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, zero_smul, add_zero, frame_action, smul_add, smul_smul]
  · have hd := (denom_line z v).continuousAt
    filter_upwards [hd.eventually_ne (by simpa using hz.ne')] with t ht
    exact factorization ht

/-- The differential on the full positive-denominator domain. -/
theorem deriv_g (hz : 0 < d z) :
    HasFDerivAt g (scale z • (L z).toLin'.toContinuousLinearMap) z := by
  have hd := ((contDiffAt_g hz).differentiableAt (by simp)).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hv : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by simpa using hd
  have hv' := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • v)
    (f' := v) (l := g) (l' := fderiv ℝ g z) 0 hv (line_deriv z v)
  simp only [Function.comp_def] at hv'
  change fderiv ℝ g z v = scale z • (L z).mulVec v
  exact hv'.unique (g_line hz v)

/-- The reflected chart has the reflected differential on both sides. -/
theorem deriv_gInv (hz : 0 < dInv z) :
    HasFDerivAt gInv (invScale z • (LInv z).toLin'.toContinuousLinearMap) z := by
  have hr (y : Point 2) : HasFDerivAt rho spatial y := by
    rw [← funext spatial_apply]
    exact spatial.hasFDerivAt
  have hd : 0 < d (rho z) := by rwa [d_reflected]
  have he := (hr (g (rho z))).comp z ((deriv_g hd).comp z (hr z))
  rw [show rho ∘ g ∘ rho = gInv from funext g_reflected] at he
  refine he.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change reflection.mulVec (scale (rho z) • (L (rho z)).mulVec (reflection.mulVec v)) =
    invScale z • (LInv z).mulVec v
  rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, normalized_inv, scale, d_reflected, invScale]

end StressTensor.IsingIII.DoubleCone
end
