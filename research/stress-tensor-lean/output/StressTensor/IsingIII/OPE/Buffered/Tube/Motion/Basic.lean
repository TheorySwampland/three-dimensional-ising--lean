module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry
public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary

/-! The Euclidean basis corresponding to the ten real Ward generators.
The phase converts each Euclidean infinitesimal action to its real-time
normalization. The slot derivative uses only real Euclidean directions. -/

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

def translation (a : Fin 3) : ConformalCharge.Generator :=
  ⟨Pi.single a 1, 0, 0, 0, by simp⟩

def rotation (a b : Fin 3) : ConformalCharge.Generator :=
  ⟨0, Matrix.single a b 1 - Matrix.single b a 1, 0, 0,
    by rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]⟩

def dilation : ConformalCharge.Generator := ⟨0, 0, 1, 0, by simp⟩

def special (a : Fin 3) : ConformalCharge.Generator :=
  ⟨0, 0, 0, Pi.single a 1, by simp⟩

def generator (k : Fin 10) : ConformalCharge.Generator :=
  ![translation 0, translation 1, translation 2, rotation 0 1, rotation 0 2, rotation 1 2,
    dilation, special 0, special 1, special 2] k

def phase (k : Fin 10) : ℂ :=
  ![-Complex.I, 1, 1, -Complex.I, -Complex.I, 1, 1, Complex.I, -1, -1] k

/-- The change of one scalar insertion under a Euclidean infinitesimal motion. -/
def euclidean (F : ComplexConfig 2 n → ℂ) (Δ : ℝ) (i : Fin n)
    (g : ConformalCharge.Generator) (x : Config 2 n) : ℂ :=
  (∑ a : Fin 3, (ConformalCharge.velocity g (x i) a : ℂ) *
    fderiv ℝ (fun X => F (wickRotate X)) x (Pi.single i (Pi.single a 1))) +
    (Δ : ℂ) * ConformalCharge.dilation g (x i) * F (wickRotate x)

#check @generator
#print axioms generator
#check @phase
#print axioms phase
#check @euclidean
#print axioms euclidean

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
