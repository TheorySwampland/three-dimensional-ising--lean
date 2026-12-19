module

import StressTensor.IsingIII.TTT.Ward.Main
import StressTensor.IsingIII.TTT.Ward.Sum

/-! The two-column statement, the stress charge and the actual Ising sum. -/

open StressTensor.IsingIII.TTT.Ward StressTensor.IsingIII.TTT QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open WardSum

#check @coordinates_unique
#print axioms coordinates_unique
#check @universal_decomposition
#print axioms universal_decomposition
#check @charge_of_stress
#print axioms charge_of_stress
#check @angular_trace
#print axioms angular_trace
#check @integral_far
#print axioms integral_far
#check @integrated_trace
#print axioms integrated_trace
#check @ward_identity
#print axioms ward_identity
#check @sum_of_charge
#print axioms sum_of_charge
#check @stress_three_point_sum
#print axioms stress_three_point_sum
