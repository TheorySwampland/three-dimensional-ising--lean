module

import StressTensor.IsingIII.RealTime.Local.Separated

open StressTensor.IsingIII.RealTime

set_option pp.proofs true

#check @Schur.SymmetricGraph.approx_limit
#check @Schur.SymmetricGraph.approx_mem
#check @Schur.SymmetricGraph.approx_selfAdjoint
#check @Schur.Controlled.symmetricGraph
#check @Schur.Controlled.smooth_pair
#check @Schur.duality
#check @Chain.magnetic_affiliated
#check @Source.wedge_affiliated
#check @Separate.of_wedge
#check @Separate.window_test
#check @Separate.window_window
#check @Separate.opposite_eq
#check @SchwartzMap.tendsto_smulLeftCLM_comp_smul

#check @Local.unique
#check @Local.approx_pair
#check @Local.weak
#check @Local.exchange
#check @Local.commute
#check @Local.controlled_weak
#check @Local.controlled_exchange
#check @Local.controlled
#check @Local.closed_limit
#check @Local.commute_of_limits
#check @Local.wedge
#check @Local.tensor_magnetic_of_affiliated
#check @Local.tensor_tensor_of_affiliated
#check @Local.bump
#check @Local.cut
#check @Local.cut_support
#check @Local.cut_limit
#check @Local.cutWindow
#check @Local.cut_window_limit
#check @Local.tensor_limit
#check @Local.tensor_add
#check @Local.tensor_vector_add
#check @Local.magnetic_limit
#check @Local.magnetic_add
#check @Local.magnetic_vector_add
#check @Local.tensor_magnetic
#check @Local.tensor_tensor
#check @Local.tensor_magnetic_compact
#check @Local.tensor_tensor_compact
#check @Local.tensor_magnetic_separated
#check @Local.tensor_tensor_separated
#check @Local.magnetic_wedge
#check @Local.magnetic_compact
#check @Local.magnetic_separated
#check @Local.single
#check @Local.single_support
#check @Local.tensor_single
#check @Local.stress_magnetic_real
#check @Local.stress_stress_real
#check @Local.part_support
#check @Local.complex_left
#check @Local.complex_pair
#check @Local.magnetic_magnetic
#check @Local.stress_magnetic
#check @Local.magnetic_stress
#check @Local.stress_stress

#print axioms Local.unique
#print axioms Local.approx_pair
#print axioms Local.weak
#print axioms Local.exchange
#print axioms Local.commute
#print axioms Local.controlled_weak
#print axioms Local.controlled_exchange
#print axioms Local.controlled
#print axioms Local.closed_limit
#print axioms Local.commute_of_limits
#print axioms Local.wedge
#print axioms Local.tensor_magnetic_of_affiliated
#print axioms Local.tensor_tensor_of_affiliated
#print axioms Local.bump
#print axioms Local.cut
#print axioms Local.cut_support
#print axioms Local.cut_limit
#print axioms Local.cutWindow
#print axioms Local.cut_window_limit
#print axioms Local.tensor_limit
#print axioms Local.tensor_add
#print axioms Local.tensor_vector_add
#print axioms Local.magnetic_limit
#print axioms Local.magnetic_add
#print axioms Local.magnetic_vector_add
#print axioms Local.tensor_magnetic
#print axioms Local.tensor_tensor
#print axioms Local.tensor_magnetic_compact
#print axioms Local.tensor_tensor_compact
#print axioms Local.tensor_magnetic_separated
#print axioms Local.tensor_tensor_separated
#print axioms Local.magnetic_wedge
#print axioms Local.magnetic_compact
#print axioms Local.magnetic_separated
#print axioms Local.single
#print axioms Local.single_support
#print axioms Local.tensor_single
#print axioms Local.stress_magnetic_real
#print axioms Local.stress_stress_real
#print axioms Local.part_support
#print axioms Local.complex_left
#print axioms Local.complex_pair
#print axioms Local.magnetic_magnetic
#print axioms Local.stress_magnetic
#print axioms Local.magnetic_stress
#print axioms Local.stress_stress
