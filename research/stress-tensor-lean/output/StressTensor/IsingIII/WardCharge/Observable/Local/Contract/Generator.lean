module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Contract.Basis
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The ten Ward velocities have polynomial growth with all derivatives.
The conformal factor in the raised-index equation is exactly the weight
prescribed for that same generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

private theorem coordinate_growth (i : Fin 3) :
    Function.HasTemperateGrowth (fun x : Point 2 => x i) :=
  (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).hasTemperateGrowth

private theorem special_growth (i j : Fin 3) :
    Function.HasTemperateGrowth (fun x => Ward.special i x j) := by
  have h : Function.HasTemperateGrowth (Ward.pairing i) := by
    by_cases hi : i = 0
    · subst i
      exact coordinate_growth 0
    · unfold Ward.pairing
      simp only [ite_eq_right hi]
      exact (coordinate_growth i).neg
  have hq := (((coordinate_growth 0).pow 2).sub ((coordinate_growth 1).pow 2)).sub
    ((coordinate_growth 2).pow 2)
  exact (((Function.HasTemperateGrowth.const (2 : ℝ)).mul h).mul (coordinate_growth j)).sub
    (hq.mul (Function.HasTemperateGrowth.const ((Pi.single i 1 : Point 2) j)))

theorem realBasis_temperate (k : Fin 10) : Temperate (realBasis k) := by
  intro j
  apply Complex.hasTemperateGrowth_ofReal.comp (f := fun x => Ward.velocity k x j)
  fin_cases k
  · exact Function.HasTemperateGrowth.const (![1, 0, 0] j)
  · exact Function.HasTemperateGrowth.const (![0, 1, 0] j)
  · exact Function.HasTemperateGrowth.const (![0, 0, 1] j)
  · fin_cases j
    · exact coordinate_growth 1
    · exact coordinate_growth 0
    · exact Function.HasTemperateGrowth.const 0
  · fin_cases j
    · exact coordinate_growth 2
    · exact Function.HasTemperateGrowth.const 0
    · exact coordinate_growth 0
  · fin_cases j
    · exact Function.HasTemperateGrowth.const 0
    · exact coordinate_growth 2
    · exact (coordinate_growth 1).neg
  · exact coordinate_growth j
  · exact special_growth 0 j
  · exact special_growth 1 j
  · exact special_growth 2 j

def specialDerivative (a : Fin 3) (x v : Point 2) : Point 2 :=
  (2 * Ward.pairing a x) • v + (2 * Ward.pairing a v) • x -
    (2 * x 0 * v 0 - 2 * x 1 * v 1 - 2 * x 2 * v 2) • Pi.single a 1

private theorem line_derivative (x v : Point 2) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

private theorem special_derivative (a : Fin 3) (x v : Point 2) :
    HasDerivAt (fun t : ℝ => Ward.special a (x + t • v)) (specialDerivative a x v) 0 := by
  have hd := hasDerivAt_pi.mp (line_derivative x v)
  have hp : HasDerivAt (fun t : ℝ => Ward.pairing a (x + t • v)) (Ward.pairing a v) 0 := by
    by_cases ha : a = 0
    · subst a
      exact hd 0
    · simpa only [Ward.pairing, ite_eq_right ha] using! (hd a).neg
  have hq := (((hd 0).fun_pow 2).fun_sub ((hd 1).fun_pow 2)).fun_sub ((hd 2).fun_pow 2)
  have hs := ((hp.const_mul 2).fun_smul (line_derivative x v)).fun_sub
    (hq.smul_const (Pi.single a 1 : Point 2))
  simpa only [Ward.special, specialDerivative, zero_smul, add_zero, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] using hs

/-- Real directional derivative in the same order as the Ward basis. -/
def velocityDerivative (k : Fin 10) (x v : Point 2) : Point 2 :=
  ![0, 0, 0, ![v 1, v 0, 0], ![v 2, 0, v 0], ![0, v 2, -v 1], v,
    specialDerivative 0 x v, specialDerivative 1 x v, specialDerivative 2 x v] k

theorem velocity_derivative (k : Fin 10) (x v : Point 2) :
    HasDerivAt (fun t : ℝ => Ward.velocity k (x + t • v)) (velocityDerivative k x v) 0 := by
  have hd := hasDerivAt_pi.mp (line_derivative x v)
  have hz := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  fin_cases k
  · exact hasDerivAt_const (0 : ℝ) (![1, 0, 0] : Point 2)
  · exact hasDerivAt_const (0 : ℝ) (![0, 1, 0] : Point 2)
  · exact hasDerivAt_const (0 : ℝ) (![0, 0, 1] : Point 2)
  · refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hd 1
    · exact hd 0
    · exact hz
  · refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hd 2
    · exact hz
    · exact hd 0
  · refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hz
    · exact hd 2
    · exact (hd 1).neg
  · exact line_derivative x v
  · exact special_derivative 0 x v
  · exact special_derivative 1 x v
  · exact special_derivative 2 x v

theorem realBasis_derivative (k : Fin 10) (x v : Point 2) (j : Fin 3) :
    lineDeriv ℝ (fun y => realBasis k y j) x v = velocityDerivative k x v j :=
  (hasDerivAt_pi.mp (velocity_derivative k x v) j).ofReal_comp.deriv

set_option maxHeartbeats 1000000 in
theorem realBasis_equation (k : Fin 10) (x : Point 2) (i j : Fin 3) :
    sign i * lineDeriv ℝ (fun y => realBasis k y j) x (Pi.single i 1) +
      sign j * lineDeriv ℝ (fun y => realBasis k y i) x (Pi.single j 1) =
        if i = j then 2 * sign i * Ward.weight k x else 0 := by
  rw [realBasis_derivative, realBasis_derivative]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [sign, velocityDerivative, specialDerivative, Ward.pairing, Ward.weight,
      Pi.single_apply] <;> ring

theorem realBasis_killing (k : Fin 10) : Killing (realBasis k) :=
  ⟨fun x => Ward.weight k x, realBasis_equation k⟩

#check @coordinate_growth
#print axioms coordinate_growth
#check @special_growth
#print axioms special_growth
#check @line_derivative
#print axioms line_derivative
#check @special_derivative
#print axioms special_derivative
#check @realBasis_temperate
#print axioms realBasis_temperate
#check @specialDerivative
#print axioms specialDerivative
#check @velocityDerivative
#print axioms velocityDerivative
#check @velocity_derivative
#print axioms velocity_derivative
#check @realBasis_derivative
#print axioms realBasis_derivative
#check @realBasis_equation
#print axioms realBasis_equation
#check @realBasis_killing
#print axioms realBasis_killing

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
