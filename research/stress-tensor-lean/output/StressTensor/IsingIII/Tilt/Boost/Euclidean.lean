module

public import StressTensor.IsingIII.Tilt.Boost.Main
import UniqueCFT.Conformal.Radial.Chart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Euclidean geometry of the continued boost. The rotations are linear,
preserve Euclidean radius and vary continuously in all three arguments. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Matrix UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

#check @Matrix.mulVec_add
#check @Matrix.mulVec_smul
#check @SpatialRotation.length
#check @Radial.Chart.sq_radius
#check @Real.sin_sq_add_cos_sq
#check @LinearMap.toContinuousLinearMap
#check @continuous_subtypeVal
#check @continuous_finsetSum
#check @Continuous.inv
#check @rotate_add
#check @rotate_zero

theorem rotate_add_points (v : Circle) (t : ℝ) (x y : Point 2) :
    rotate v t (x+y) = rotate v t x + rotate v t y := by
  have ha (a b : Point 2) :
      QuarterTurn.rotate t (a+b) = QuarterTurn.rotate t a + QuarterTurn.rotate t b := by
    funext i
    fin_cases i <;> simp [QuarterTurn.rotate] <;> ring
  unfold rotate
  rw [mulVec_add, ha, mulVec_add]

theorem rotate_smul (v : Circle) (t r : ℝ) (x : Point 2) :
    rotate v t (r • x) = r • rotate v t x := by
  have hs (a : Point 2) : QuarterTurn.rotate t (r • a) = r • QuarterTurn.rotate t a := by
    funext i
    fin_cases i <;> simp [QuarterTurn.rotate] <;> ring
  unfold rotate
  rw [mulVec_smul, hs, mulVec_smul]

def rotate_linear (v : Circle) (t : ℝ) : Point 2 →L[ℝ] Point 2 :=
  ({ toFun := rotate v t
     map_add' := rotate_add_points v t
     map_smul' := rotate_smul v t } : Point 2 →ₗ[ℝ] Point 2).toContinuousLinearMap

@[simp] theorem rotate_linear_apply (v : Circle) (t : ℝ) (x : Point 2) :
    rotate_linear v t x = rotate v t x := rfl

theorem rotate_sub (v : Circle) (t : ℝ) (x y : Point 2) :
    rotate v t (x-y) = rotate v t x - rotate v t y :=
  map_sub (rotate_linear v t) x y

private theorem spatial_radius (v : Circle) (x : Point 2) :
    radius (SpatialRotation.matrix v *ᵥ x) = radius x := by
  apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
    (show 0 ≤ radius _ from Real.sqrt_nonneg _)).mp
  rw [Radial.Chart.sq_radius, Radial.Chart.sq_radius]
  simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * SpatialRotation.length v

theorem rotate_radius (v : Circle) (t : ℝ) (x : Point 2) :
    radius (rotate v t x) = radius x := by
  have ht (a : Point 2) : radius (QuarterTurn.rotate t a) = radius a := by
    apply (sq_eq_sq₀ (show 0 ≤ radius _ from Real.sqrt_nonneg _)
      (show 0 ≤ radius _ from Real.sqrt_nonneg _)).mp
    rw [Radial.Chart.sq_radius, Radial.Chart.sq_radius]
    simp [QuarterTurn.rotate]
    linear_combination (a 0 ^ 2 + a 1 ^ 2) * Real.sin_sq_add_cos_sq t
  rw [rotate, spatial_radius, ht, spatial_radius]

theorem rotate_injective (v : Circle) (t : ℝ) : Function.Injective (rotate v t) := by
  intro x y h
  simpa only [← rotate_add, neg_add_cancel, rotate_zero] using congrArg (rotate v (-t)) h

private theorem spatial_continuous {E : Type} [TopologicalSpace E]
    {v : E → Circle} {x : E → Point 2} (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun q => SpatialRotation.matrix (v q) *ᵥ x q) := by
  have hc : Continuous (fun q => (v q : ℂ)) := continuous_subtypeVal.comp hv
  have hr := Complex.continuous_re.comp hc
  have hi := Complex.continuous_im.comp hc
  have hm (i j : Fin 3) : Continuous (fun q => SpatialRotation.matrix (v q) i j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact hr | exact hi | exact hi.neg
  refine continuous_pi fun i => ?_
  change Continuous (fun q => ∑ j, SpatialRotation.matrix (v q) i j * x q j)
  exact continuous_finsetSum _ fun j _ => (hm i j).mul ((continuous_apply j).comp hx)

theorem continuous_rotate :
    Continuous (fun q : Circle × ℝ × Point 2 => rotate q.1 q.2.1 q.2.2) := by
  have hv : Continuous (fun q : Circle × ℝ × Point 2 => q.1) := continuous_fst
  have ht : Continuous (fun q : Circle × ℝ × Point 2 => q.2.1) := continuous_snd.fst
  have hx : Continuous (fun q : Circle × ℝ × Point 2 => SpatialRotation.matrix q.1 *ᵥ q.2.2) :=
    spatial_continuous hv continuous_snd.snd
  have he (i : Fin 3) := (continuous_apply i).comp hx
  have hc := Real.continuous_cos.comp ht
  have hs := Real.continuous_sin.comp ht
  have ha : Continuous (fun q : Circle × ℝ × Point 2 =>
      QuarterTurn.rotate q.2.1 (SpatialRotation.matrix q.1 *ᵥ q.2.2)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((he 0).mul hc).add ((he 1).mul hs)
    · exact ((he 1).mul hc).sub ((he 0).mul hs)
    · exact he 2
  exact spatial_continuous hv.inv ha

#check @rotate_add_points
#print axioms rotate_add_points
#check @rotate_smul
#print axioms rotate_smul
#check @rotate_linear
#print axioms rotate_linear
#check @rotate_linear_apply
#print axioms rotate_linear_apply
#check @rotate_sub
#print axioms rotate_sub
#check @rotate_radius
#print axioms rotate_radius
#check @rotate_injective
#print axioms rotate_injective
#check @continuous_rotate
#print axioms continuous_rotate

end StressTensor.IsingIII.Tilt
end
