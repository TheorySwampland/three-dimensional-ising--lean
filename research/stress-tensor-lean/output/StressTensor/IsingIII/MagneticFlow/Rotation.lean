module

public import StressTensor.IsingIII.MagneticFlow.Flow
public import UniqueCFT.Conformal.Spectrum.RotationAction
import UniqueCFT.Field.GNS.SchwartzMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # Spatial rotation in the physical Ward basis -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.WardCharge.Observable.Local (LocalOrbits)
open StressTensor.IsingIII.FieldIdentity (LocalWord)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped ContDiff
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {k : Fin 10}

open UniqueCFT.GNS.Spectrum.SpatialRotation (letter physical matrix)
open UniqueCFT.Diamond (WordFlow)

/-- The inverse rotation is the argument of the test, so its velocity
is the negative of the vector field in the physical basis. -/
def turn (t : ℝ) : Point 2 ≃L[ℝ] Point 2 := (physical (Circle.exp t)).symm

theorem turn_coord (t : ℝ) (x : Point 2) :
    turn t x = ![x 0, Real.cos t * x 1 - Real.sin t * x 2,
      Real.sin t * x 1 + Real.cos t * x 2] := by
  change (matrix (Circle.exp t)⁻¹).mulVec x = _
  rw [← Circle.exp_neg]
  simp only [matrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

theorem turn_zero (x : Point 2) : turn 0 x = x := by
  funext i
  fin_cases i <;> simp [turn_coord]

theorem turn_add (s t : ℝ) (x : Point 2) :
    turn (s+t) x = turn t (turn s x) := by
  funext i
  fin_cases i <;> simp [turn_coord, Real.cos_add, Real.sin_add] <;> ring

theorem turn_smooth : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => turn p.1 p.2) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [turn_coord] <;> fun_prop

theorem turn_derivative (x : Point 2) :
    HasDerivAt (fun t => turn t x) (-Ward.velocity 5 x) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · simpa [turn_coord, Ward.velocity] using hasDerivAt_const (0 : ℝ) (x 0)
  · simpa [turn_coord, Ward.velocity] using!
      (hc.mul_const (x 1)).sub (hs.mul_const (x 2))
  · simpa [turn_coord, Ward.velocity] using!
      (hs.mul_const (x 1)).add (hc.mul_const (x 2))

theorem letter_limit_rotation (f : RealTest) :
    Tendsto (fun t => letter (Circle.exp t) f) (𝓝 0) (𝓝 f) := by
  have hc : Continuous (fun t => (turn t).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro x
    change Continuous (fun t : ℝ => turn t x)
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [turn_coord] <;> fun_prop
  have he : (turn 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ (Point 2) :=
    ContinuousLinearMap.ext (turn_zero)
  exact GNS.tendsto_schwartz_comp (e := turn) (hc.tendsto' 0 _ he) f

def rotationFlow (R : WightmanFamily 2) : WordFlow R where
  test t := letter (Circle.exp t)
  zero := by
    funext f
    ext x
    change f (turn 0 x) = f x
    rw [turn_zero]
  add s t := by
    funext f
    ext x
    change f (turn (s+t) x) = f (turn t (turn s x))
    rw [turn_add]
  preserves t := SpatialRotation.preserves R (Circle.exp t)

def rotationGroup (R : WightmanFamily 2) : OneParameterUnitaryGroup (GNS.space R) :=
  (rotationFlow R).group fun f => (letter_limit_rotation f).mono_left nhdsWithin_le_nhds

theorem rotation (R : WightmanFamily 2) (Δ : ℝ) : Acts R Δ 5 (rotationGroup R) := by
  refine acts_of_flow (rotationFlow R) (a := fun _ => 1) (L := fun t => turn t)
    ?_ turn_zero turn_smooth contDiff_const rfl ?_ turn_derivative letter_limit_rotation
    _ (rotationFlow R).action_vector ?_
  · intro t f x
    rw [one_mul]
    rfl
  · intro x
    change HasDerivAt _ ((Δ-3)*0) 0
    rw [mul_zero]
    exact hasDerivAt_const _ _
  intro t x
  rw [← turn_add, add_neg_cancel, turn_zero]

end StressTensor.IsingIII.MagneticFlow
