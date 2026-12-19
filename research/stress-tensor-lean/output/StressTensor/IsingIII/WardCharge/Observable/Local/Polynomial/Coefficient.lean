module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial.Basic

/-! Translation of the origin in the ten-dimensional Ward algebra.
The rows are in the order of the real-time generators. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology

open StressTensor.IsingIII.RealTime.Tube (realPoint)

/-- The row of a translated generator consists of its constant term,
its infinitesimal Lorentz and dilation coefficients, and its quadratic term. -/
def entry (k l : Fin 10) : Factor :=
  let O := Factor.const 0
  let I := Factor.const 1
  let t := Factor.coord 0
  let x := Factor.coord 1
  let y := Factor.coord 2
  let neg := (Factor.const (-1)).mul
  let T := (Factor.const 2).mul t
  let X := (Factor.const 2).mul x
  let Y := (Factor.const 2).mul y
  let tt := t.mul t
  let xx := x.mul x
  let yy := y.mul y
  ![![I,O,O, O,O,O, O, O,O,O],
    ![O,I,O, O,O,O, O, O,O,O],
    ![O,O,I, O,O,O, O, O,O,O],
    ![x,t,O, I,O,O, O, O,O,O],
    ![y,O,t, O,I,O, O, O,O,O],
    ![O,y,neg x, O,O,I, O, O,O,O],
    ![t,x,y, O,O,O, I, O,O,O],
    ![tt.add (xx.add yy), T.mul x, T.mul y, X,Y,O, T, I,O,O],
    ![neg (T.mul x), yy.add (neg (tt.add xx)), neg (X.mul y), neg T,O,Y, neg X, O,I,O],
    ![neg (T.mul y), neg (X.mul y), xx.add (neg (tt.add yy)), O,neg T,neg X, neg Y, O,O,I]] k l

/-- Translation coefficients on complex coordinates. -/
def coeff (k l : Fin 10) (z : Fin 3 → ℂ) : ℂ := (entry k l).eval z

/-- The real multiplier associated with the same translation coefficient. -/
def weighted (k l : Fin 10) (f : RealTest) : RealTest := (entry k l).weight f

theorem coeff_real (k l : Fin 10) (x : Point 2) :
    coeff k l (realPoint x) = ((entry k l).real x : ℂ) :=
  (entry k l).eval_real x

theorem weighted_apply (k l : Fin 10) (f : RealTest) (x : Point 2) :
    weighted k l f x = (entry k l).real x * f x :=
  (entry k l).weight_apply f x

theorem weighted_complex (k l : Fin 10) (f : RealTest) (x : Point 2) :
    (weighted k l f x : ℂ) = coeff k l (realPoint x) * f x := by
  rw [weighted_apply, coeff_real, Complex.ofReal_mul]

theorem weighted_support (k l : Fin 10) (f : RealTest) :
    tsupport ⇑(weighted k l f) ⊆ tsupport ⇑f :=
  (entry k l).support f

theorem weighted_compact (k l : Fin 10) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(weighted k l f) :=
  (entry k l).compact hf

end StressTensor.IsingIII.WardCharge.Observable.Local.Polynomial
end
