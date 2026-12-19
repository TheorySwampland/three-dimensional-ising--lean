module

public import StressTensor.IsingIII.Tilt.Boost.Basic
public import StressTensor.IsingIII.QuarterTurn.Geometry
import StressTensor.IsingIII.RealTime.Continuation.Lorentz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! On the imaginary rapidity axis, the Lorentz action rotates the
Wick configuration in the plane of the time axis and the chosen
spatial direction. No ordering condition is needed for this identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Matrix UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open RealTime.Candidate (liftMatrix act)
open QFTInfra.WickRotationReconstruction (wickRotate)

#check @StressTensor.IsingIII.RealTime.Continuation.act_mul
#check @StressTensor.IsingIII.QuarterTurn.boosted_vertical
#check @UniqueCFT.GNS.Spectrum.SpatialRotation.physical
#check @Matrix.mulVec_mulVec

def rotate (v : Circle) (t : ℝ) (x : Point 2) : Point 2 :=
  SpatialRotation.matrix v⁻¹ *ᵥ QuarterTurn.rotate t (SpatialRotation.matrix v *ᵥ x)

theorem rotate_time (v : Circle) (t : ℝ) (x : Point 2) :
    rotate v t x 0 = clock v t x := by
  have ht (a : Circle) (y : Point 2) : (SpatialRotation.matrix a *ᵥ y) 0 = y 0 := by
    simp [SpatialRotation.matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hp : (SpatialRotation.matrix v *ᵥ x) 1 = proj v x := by
    simp [SpatialRotation.matrix, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [rotate, ht]
  change (SpatialRotation.matrix v *ᵥ x) 0 * Real.cos t +
    (SpatialRotation.matrix v *ᵥ x) 1 * Real.sin t = _
  rw [ht, hp, clock, mul_comm (x 0), mul_comm (proj v x)]

theorem rotate_zero (v : Circle) (x : Point 2) : rotate v 0 x = x := by
  have hz (y : Point 2) : QuarterTurn.rotate 0 y = y := by
    funext i
    fin_cases i <;> simp [QuarterTurn.rotate]
  rw [rotate, hz, mulVec_mulVec, SpatialRotation.inverse, one_mulVec]

theorem rotate_add (v : Circle) (s t : ℝ) (x : Point 2) :
    rotate v (s+t) x = rotate v s (rotate v t x) := by
  have ha (y : Point 2) :
      QuarterTurn.rotate (s+t) y = QuarterTurn.rotate s (QuarterTurn.rotate t y) := by
    funext i
    fin_cases i <;> simp [QuarterTurn.rotate, Real.sin_add, Real.cos_add] <;> ring
  have hi : SpatialRotation.matrix v * SpatialRotation.matrix v⁻¹ = 1 := by
    simpa only [inv_inv] using SpatialRotation.inverse v⁻¹
  rw [rotate, rotate, rotate, mulVec_mulVec, hi, one_mulVec, ha]

theorem rotate_continuous (v : Circle) (x : Point 2) :
    Continuous (fun t => rotate v t x) := by
  have hc : Continuous (fun t => QuarterTurn.rotate t (SpatialRotation.matrix v *ᵥ x)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [QuarterTurn.rotate] <;> fun_prop
  exact (SpatialRotation.physical v⁻¹).continuous.comp hc

theorem spatial_wick (v : Circle) {n : ℕ} (X : Config 2 n) :
    act (liftMatrix (SpatialRotation.matrix v)) (wickRotate X) =
      wickRotate ((SpatialRotation.matrix v).mulVec ∘ X) := by
  funext k i
  fin_cases i <;> norm_num [act, liftMatrix, SpatialRotation.matrix,
    wickRotate, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem axisPath_wick (t : ℝ) {n : ℕ} (X : Config 2 n) :
    act (axisPath ((t : ℂ) * Complex.I)) (wickRotate X) = wickRotate (QuarterTurn.rotate t ∘ X) := by
  rw [← QuarterTurn.boosted_vertical]
  funext k i
  fin_cases i <;> simp [act, axisPath, QuarterTurn.boosted, QuarterTurn.boost,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem path_wick (v : Circle) (t : ℝ) {n : ℕ} (X : Config 2 n) :
    act (path v ((t : ℂ) * Complex.I)) (wickRotate X) = wickRotate (rotate v t ∘ X) := by
  have he : rotate v t ∘ X = (SpatialRotation.matrix v⁻¹).mulVec ∘
      (QuarterTurn.rotate t ∘ ((SpatialRotation.matrix v).mulVec ∘ X)) := rfl
  rw [he, path, RealTime.Continuation.act_mul, RealTime.Continuation.act_mul,
    spatial_wick, axisPath_wick, spatial_wick]

#check @rotate
#print axioms rotate
#check @rotate_time
#print axioms rotate_time
#check @rotate_zero
#print axioms rotate_zero
#check @rotate_add
#print axioms rotate_add
#check @rotate_continuous
#print axioms rotate_continuous
#check @spatial_wick
#print axioms spatial_wick
#check @axisPath_wick
#print axioms axisPath_wick
#check @path_wick
#print axioms path_wick

end StressTensor.IsingIII.Tilt
end
