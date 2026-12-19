module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Wick.Chain
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Polynomial
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-! The ten real-time polynomial motions on the Wick slice. A single
phase converts both the vector and scalar parts of each generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {n : ℕ}

#check @UniqueCFT.radius_sq_eq_dotProduct
#check @Matrix.single_mulVec_eq

theorem wick_scale (k : Fin 10) (x : Config 2 n) (i : Fin n) :
    scale k (wickRotate x i) =
      phase k * (ConformalCharge.dilation (generator k) (x i) : ℂ) := by
  fin_cases k <;>
    simp [scale, generator, phase, translation, rotation, dilation, special,
      ConformalCharge.dilation, wickRotate]
  ring

theorem wick_speed (k : Fin 10) (x : Config 2 n) (i : Fin n) :
    speed k (wickRotate x i) =
      fun b => phase k * (ConformalCharge.velocity (generator k) (x i) b : ℂ) *
        coordinateFactor b := by
  funext b
  fin_cases k <;> fin_cases b <;>
    simp [speed, generator, phase, translation, rotation, dilation, special,
      ConformalCharge.velocity, Matrix.sub_mulVec, Matrix.single_mulVec_eq, specialC,
      pairingC, coordinateFactor, wickRotate, UniqueCFT.radius_sq_eq_dotProduct, dotProduct,
      Fin.sum_univ_three, Pi.single_apply] <;> ring_nf
  all_goals simp [Complex.I_sq]

#check @wick_scale
#print axioms wick_scale
#check @wick_speed
#print axioms wick_speed

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
