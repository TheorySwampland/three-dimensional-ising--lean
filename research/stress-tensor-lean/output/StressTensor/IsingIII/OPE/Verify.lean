module

import StressTensor.IsingIII.OPE.Calibration
import StressTensor.IsingIII.OPE.Direction
import StressTensor.IsingIII.OPE.Transfer
import StressTensor.IsingIII.OPE.Main

#check @StressTensor.IsingIII.OPE.calibrated_fusion
#print axioms StressTensor.IsingIII.OPE.calibrated_fusion

#check @StressTensor.IsingIII.OPE.tendsto_pair
#print axioms StressTensor.IsingIII.OPE.tendsto_pair

#check @StressTensor.IsingIII.OPE.fusion_of_stress
#print axioms StressTensor.IsingIII.OPE.fusion_of_stress

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair

#check @tendsto_magnetic_pair_difference
#print axioms tendsto_magnetic_pair_difference
