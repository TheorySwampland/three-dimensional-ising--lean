module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Basic
public import UniqueCFT.Conformal.Tube.Ordered
public import UniqueCFT.Conformal.Tube.Derivative

/-! A real displacement of an insertion on the Wick section moves one
complex coordinate. Time acquires a factor of i and space is unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {n : ℕ}

#check @UniqueCFT.Tube.wickLinear
#check @UniqueCFT.Tube.isOpen_tube

def coordinateFactor (a : Fin 3) : ℂ := if a = 0 then Complex.I else 1

theorem wick_coordinate (i : Fin n) (a : Fin 3) :
    UniqueCFT.Tube.wickLinear n (Pi.single i (Pi.single a 1)) =
      coordinateFactor a • (Pi.single i (Pi.single a 1) : ComplexConfig 2 n) := by
  funext j b
  change wickRotate (Pi.single i (Pi.single a 1) : Config 2 n) j b = _
  by_cases hji : j = i
  · subst j
    fin_cases a <;> fin_cases b <;> norm_num [wickRotate, coordinateFactor, Pi.single_apply]
  · simp [wickRotate, hji]

theorem wick_coordinate_derivative {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n)) {x : Config 2 n}
    (hx : wickRotate x ∈ forwardTube 2 n) (i : Fin n) (a : Fin 3) :
    fderiv ℝ (fun X => F (wickRotate X)) x (Pi.single i (Pi.single a 1)) =
      coordinateFactor a * fderiv ℂ F (wickRotate x) (Pi.single i (Pi.single a 1)) := by
  have hd := hF.differentiableAt ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hx)
  have hc := (hd.hasFDerivAt.restrictScalars ℝ).comp x (UniqueCFT.Tube.wickLinear n).hasFDerivAt
  rw [show (fun X => F (wickRotate X)) = F ∘ wickRotate from rfl,
    hc.fderiv, ContinuousLinearMap.comp_apply, wick_coordinate,
    ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]

#check @coordinateFactor
#print axioms coordinateFactor
#check @wick_coordinate
#print axioms wick_coordinate
#check @wick_coordinate_derivative
#print axioms wick_coordinate_derivative

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
