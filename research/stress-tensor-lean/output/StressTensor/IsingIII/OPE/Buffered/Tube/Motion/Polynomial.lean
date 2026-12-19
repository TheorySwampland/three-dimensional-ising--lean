module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Basic

/-! Polynomial continuation of the real-time conformal generators to
the forward tube, in the coordinates used for the real boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

/-- Time-positive pairing in the coordinate basis. -/
def pairingC (a : Fin 3) (z : Fin 3 → ℂ) : ℂ := if a = 0 then z 0 else -z a

def specialC (a : Fin 3) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (2 * pairingC a z) • z - (z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) • (Pi.single a 1 : Fin 3 → ℂ)

def speed (k : Fin 10) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![z 1,z 0,0], ![z 2,0,z 0], ![0,z 2,-z 1],
    z, specialC 0 z, specialC 1 z, specialC 2 z] k

def scale (k : Fin 10) (z : Fin 3 → ℂ) : ℂ :=
  ![0,0,0,0,0,0,1,2*z 0,-2*z 1,-2*z 2] k

/-- The holomorphic differential operator acting on a single insertion. -/
def action (F : ComplexConfig 2 n → ℂ) (Δ : ℝ) (i : Fin n) (k : Fin 10)
    (z : ComplexConfig 2 n) : ℂ :=
  (∑ a : Fin 3, speed k (z i) a * fderiv ℂ F z (Pi.single i (Pi.single a 1))) +
    (Δ : ℂ) * scale k (z i) * F z

#check @pairingC
#print axioms pairingC
#check @specialC
#print axioms specialC
#check @speed
#print axioms speed
#check @scale
#print axioms scale
#check @action
#print axioms action

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
