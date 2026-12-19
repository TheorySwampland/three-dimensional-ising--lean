module

import StressTensor.IsingIII.OPE.Calibration
import StressTensor.IsingIII.OPE.Direction
import StressTensor.IsingIII.OPE.Transfer
import StressTensor.IsingIII.OPE.Main
import StressTensor.IsingIII.OPE.Exterior
import StressTensor.IsingIII.OPE.Bound
import StressTensor.IsingIII.OPE.Sphere
import StressTensor.IsingIII.OPE.Realization
import StressTensor.IsingIII.OPE.Difference
import StressTensor.IsingIII.OPE.Uniform
import StressTensor.IsingIII.OPE.Average
import StressTensor.IsingIII.OPE.Angular

#check @StressTensor.IsingIII.OPE.calibrated_fusion
#print axioms StressTensor.IsingIII.OPE.calibrated_fusion

#check @StressTensor.IsingIII.OPE.tendsto_pair
#print axioms StressTensor.IsingIII.OPE.tendsto_pair

#check @StressTensor.IsingIII.OPE.fusion_of_stress
#print axioms StressTensor.IsingIII.OPE.fusion_of_stress

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair

#check @tendsto_magnetic_pair_difference
#print axioms tendsto_magnetic_pair_difference

#check @StressTensor.IsingIII.OPE.pairError_le
#print axioms StressTensor.IsingIII.OPE.pairError_le

#check @StressTensor.IsingIII.OPE.eventually_pairError_lt
#print axioms StressTensor.IsingIII.OPE.eventually_pairError_lt

#check @StressTensor.IsingIII.OPE.shell_bound
#print axioms StressTensor.IsingIII.OPE.shell_bound

#check @StressTensor.IsingIII.OPE.eventually_shellError_lt
#print axioms StressTensor.IsingIII.OPE.eventually_shellError_lt

#check @StressTensor.IsingIII.OPE.exterior_of_stress
#print axioms StressTensor.IsingIII.OPE.exterior_of_stress

#check @StressTensor.IsingIII.OPE.ExteriorRepresentation.eventually_pair_lt
#print axioms StressTensor.IsingIII.OPE.ExteriorRepresentation.eventually_pair_lt

#check @StressTensor.IsingIII.OPE.uniform_pair_estimate
#print axioms StressTensor.IsingIII.OPE.uniform_pair_estimate

#check @StressTensor.IsingIII.OPE.tendsto_uniformlyOn_pair
#print axioms StressTensor.IsingIII.OPE.tendsto_uniformlyOn_pair

#check @StressTensor.IsingIII.OPE.angular_of_pair
#print axioms StressTensor.IsingIII.OPE.angular_of_pair

#check @Angular.uniform_angular_stress_limit
#print axioms Angular.uniform_angular_stress_limit
