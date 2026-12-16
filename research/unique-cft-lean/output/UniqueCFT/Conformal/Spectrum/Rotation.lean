module

public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Geometry.Pulse.Develop
public import Mathlib.Analysis.Complex.Isometry

/-! A spatial rotation fixes physical time and acts on the horizontal
plane in complex coordinates. The real Lorentz matrix has determinant one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.SpatialRotation

open Matrix QFTInfra.Foundation QFTInfra.Foundation.Minkowski UniqueCFT.Geometry Geometry.Pulse

def matrix (a : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,(a : ℂ).re,(a : ℂ).im; 0,-(a : ℂ).im,(a : ℂ).re]

theorem adjoint (a : Circle) : metricAdjoint (matrix a) = matrix a⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [metricAdjoint, metric, matrix, mul_apply, Fin.sum_univ_succ,
      Circle.coe_inv_eq_conj]

theorem length (a : Circle) :
    (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 :=
  Circle.normSq_coe a

theorem inverse (a : Circle) : matrix a⁻¹ * matrix a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix, mul_apply, Fin.sum_univ_succ, Circle.coe_inv_eq_conj] <;>
    linarith [length a]

theorem proper (a : Circle) : IsProperOrthochronous (matrix a) := by
  refine ⟨⟨?_,?_⟩,le_rfl⟩
  · have hm : metric ℝ 2 * metric ℝ 2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [metric, mul_apply, Fin.sum_univ_succ]
    have h := congrArg (metric ℝ 2 * ·) (inverse a)
    rw [← adjoint, metricAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hm, one_mul, mul_one] at h
    exact h
  · simp [matrix,det_fin_three]
    linarith [length a]

def physical (a : Circle) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { (matrix a).toLin' with
      invFun := (matrix a⁻¹).toLin'
      left_inv := fun x => by
        change matrix a⁻¹ *ᵥ (matrix a *ᵥ x) = _
        rw [mulVec_mulVec, inverse, one_mulVec]
      right_inv := fun x => by
        change matrix a *ᵥ (matrix a⁻¹ *ᵥ x) = _
        rw [mulVec_mulVec, show matrix a * matrix a⁻¹ = 1 by
          simpa only [inv_inv] using inverse a⁻¹, one_mulVec] }

def turn (a : Circle) : Wedge.Point ≃ₜ Wedge.Point :=
  (Diamond.nullFrame.symm.trans ((physical a).trans Diamond.nullFrame)).toHomeomorph

theorem coordinates (a : Circle) (p : Wedge.Point) :
    turn a p = Wedge.ofSpaceTime (time p) (rotation a (position p)).im
      (rotation a (position p)).re := by
  change Diamond.nullFrame (matrix a *ᵥ ![(p.2.2-p.1)/2, (p.2.2+p.1)/2, p.2.1]) = _
  ext <;> simp [Diamond.nullFrame, Wedge.ofSpaceTime, position, time, matrix,
    rotation_apply] <;> ring

theorem position_turn (a : Circle) (p : Wedge.Point) :
    position (turn a p) = rotation a (position p) := by
  rw [coordinates]
  apply Complex.ext <;> simp [position,Wedge.ofSpaceTime]

theorem time_turn (a : Circle) (p : Wedge.Point) :
    time (turn a p) = time p := by
  rw [coordinates,time,Wedge.ofSpaceTime]
  ring

theorem spacelike_turn (a : Circle) (p q : Wedge.Point) :
    Wedge.spacelike p q ↔ Wedge.spacelike (turn a p) (turn a q) := by
  rw [spacelike_dist,spacelike_dist,time_turn,time_turn,position_turn,position_turn,
    LinearIsometryEquiv.dist_map]

theorem align (x y : ℂ) (h : x ≠ y) :
    ∃ a : Circle, (rotation a x).im - (rotation a y).im = dist x y := by
  have hn : x - y ≠ 0 := sub_ne_zero.mpr h
  let a : Circle := ⟨Complex.I * (‖x-y‖ : ℂ) / (x-y), by
    change Complex.I * (‖x-y‖ : ℂ) / (x-y) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,norm_mul,Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, one_mul, div_self (norm_ne_zero_iff.mpr hn)]⟩
  refine ⟨a,?_⟩
  rw [← Complex.sub_im,← map_sub,rotation_apply,dist_eq_norm]
  change (Complex.I * (‖x-y‖ : ℂ) / (x-y) * (x-y)).im = _
  rw [div_mul_cancel₀ _ hn]
  simp

end UniqueCFT.GNS.Spectrum.SpatialRotation
end
