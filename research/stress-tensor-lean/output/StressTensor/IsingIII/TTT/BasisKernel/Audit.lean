module

import StressTensor.IsingIII.TTT.BasisKernel.Main
import StressTensor.IsingIII.TTT.BasisKernel.Column

/-! The frame-free construction, conservation, normalized basis and
existence with uniqueness on separated configurations. -/

open StressTensor.IsingIII.TTT.BasisKernel StressTensor.IsingIII.TTT QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

#check @value_profile
#print axioms value_profile
#check @kernel_conserved
#print axioms kernel_conserved
#check @admissible
#print axioms admissible
#check @readings
#print axioms readings
#check @frame_independent
#print axioms frame_independent
#check @mem_space_iff
#print axioms mem_space_iff
#check @dimension
#print axioms dimension
#check @columnBasis
#print axioms columnBasis
#check @columns_independent
#print axioms columns_independent
#check @expansion
#print axioms expansion
#check @Basis.exists_unique_separated_kernel
#print axioms Basis.exists_unique_separated_kernel
