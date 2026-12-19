module

import StressTensor.IsingIII.TTT.Main
import StressTensor.IsingIII.TTT.Realization
import StressTensor.IsingIII.TTT.Reconstruction

/-! Check the realized kernel, the unrestricted kinematic statement and
the physical identities separately. -/

open StressTensor.IsingIII.TTT QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

#check @admissible_of_stress
#print axioms admissible_of_stress
#check @angular_finite
#print axioms angular_finite
#check @axial_formula
#print axioms axial_formula
#check @angular_conservation
#print axioms angular_conservation
#check @angular_components
#print axioms angular_components
#check @beta_eq
#print axioms beta_eq
#check @delta_eq
#print axioms delta_eq
#check @reconstruct_eq
#print axioms reconstruct_eq
#check @determined
#print axioms determined
#check @three_point_reconstruction
#print axioms three_point_reconstruction
