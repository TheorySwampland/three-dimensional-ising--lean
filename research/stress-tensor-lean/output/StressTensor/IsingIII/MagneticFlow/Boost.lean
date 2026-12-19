module

public import StressTensor.IsingIII.MagneticFlow.Flow
public import UniqueCFT.Conformal.Diamond.BoostGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Rapidity and real magnetic boosts -/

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

open UniqueCFT.Diamond (boost boostTest boostGroup boostFlow boostMatrix_apply boostTest_adjoint
  boostEquiv boostEquiv_apply boostMatrix_adjoint boostTest_tendsto boostGroup_vector)

def boostSlot (j : Fin 2) : Fin 10 := if j = 0 then 3 else 4

theorem boost_velocity (j : Fin 2) (x : Point 2) :
    Ward.velocity (boostSlot j) x =
      x j.succ • Diamond.time + x 0 • Diamond.space j := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [boostSlot, Ward.velocity, Diamond.time, Diamond.space]

theorem boost_inverse_derivative (j : Fin 2) (x : Point 2) :
    HasDerivAt (fun t : ℝ => (boost j).act (-t,x))
      (-Ward.velocity (boostSlot j) x) 0 := by
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (-t) - 1) 0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.cosh.sub_const 1
  have hs : HasDerivAt (fun t : ℝ => Real.sinh (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.sinh
  have ht := ((hc.mul_const (x 0)).add (hs.mul_const (x j.succ))).smul_const Diamond.time
  have hx := ((hc.mul_const (x j.succ)).add (hs.mul_const (x 0))).smul_const (Diamond.space j)
  rw [boost_velocity]
  simpa only [boost, Pi.add_apply, zero_mul, neg_one_mul, zero_add, neg_smul,
    neg_add] using! (ht.const_add x).add hx

/-- The boost parameter has positive rapidity on the spacetime
coordinates. The scalar test is evaluated at the inverse boost. -/
theorem boosts (R : WightmanFamily 2) (Δ : ℝ) (j : Fin 2) :
    Acts R Δ (boostSlot j) (boostGroup R j) := by
  refine acts_of_flow (boostFlow R j) (a := fun _ => 1)
    (L := fun t x => (boost j).act (-t,x)) ?_ ?_ ?_ contDiff_const rfl ?_
    (boost_inverse_derivative j) (boostTest_tendsto j) _ (boostGroup_vector R j) ?_
  · intro t f x
    change boostTest j t f x = _
    rw [boostTest_adjoint, boostMatrix_adjoint, boostMatrix_apply, one_mul]
  · intro x
    rw [neg_zero, Diamond.Motion.identity]
  · simp only [boost]
    fun_prop
  · intro x
    have he : Ward.weight (boostSlot j) x = 0 := by fin_cases j <;> rfl
    rw [he, mul_zero]
    exact hasDerivAt_const _ _
  intro t x
  rw [neg_neg, ← boostEquiv_apply, ← boostEquiv_apply]
  exact (boostEquiv j t).apply_symm_apply x

end StressTensor.IsingIII.MagneticFlow
