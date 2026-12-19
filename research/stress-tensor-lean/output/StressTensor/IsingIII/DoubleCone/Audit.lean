module

import StressTensor.IsingIII.DoubleCone.Main
import StressTensor.IsingIII.DoubleCone.Region.Main

/-! Public signatures and axiom dependencies of the chart, magnetic
unitary, simultaneous graph transport and double-cone affiliation. -/

open StressTensor.IsingIII.DoubleCone

#check @convex_cone
#print axioms convex_cone
#check @convex_wedge
#print axioms convex_wedge
#check @g_bijOn
#print axioms g_bijOn
#check @g_image
#print axioms g_image
#check @chart
#print axioms chart
#check @deriv_g
#print axioms deriv_g
#check @deriv_gInv
#print axioms deriv_gInv
#check @det_fderiv_g
#print axioms det_fderiv_g
#check @det_fderiv_gInv
#print axioms det_fderiv_gInv
#check @L_square
#print axioms L_square
#check @L_future
#print axioms L_future
#check @LInv_future
#print axioms LInv_future
#check @scalarEquiv_apply
#print axioms scalarEquiv_apply
#check @tensorEquiv_apply
#print axioms tensorEquiv_apply
#check @tensorEquiv_symm_apply
#print axioms tensorEquiv_symm_apply
#check @h_theta
#print axioms h_theta
#check @k_apply
#print axioms k_apply
#check @h_distance_sq
#print axioms h_distance_sq
#check @k_distance_sq
#print axioms k_distance_sq
#check @h_bijOn_time
#print axioms h_bijOn_time
#check @k_bijOn_ball
#print axioms k_bijOn_ball
#check @euclidean_kernel
#print axioms euclidean_kernel
#check @ComplexChart.phase_component
#print axioms ComplexChart.phase_component
#check @Boundary.curved_boundary
#print axioms Boundary.curved_boundary
#check @Delay.transport
#print axioms Delay.transport
#check @Vh_vector
#print axioms Vh_vector
#check @Vh_vacuum
#print axioms Vh_vacuum
#check @Vh_words
#print axioms Vh_words
#check @Vh_magnetic
#print axioms Vh_magnetic
#check @Vh_local
#print axioms Vh_local
#check @Vh_parity
#print axioms Vh_parity
#check @Vh_tensor_graph
#print axioms Vh_tensor_graph
#check @Vh_tensor_inverse
#print axioms Vh_tensor_inverse
#check @Transfer.complex_graph
#print axioms Transfer.complex_graph
#check @Affine.boostRight_unitary
#print axioms Affine.boostRight_unitary
#check @Affine.spatial_unitary
#print axioms Affine.spatial_unitary
#check @interval_transfer
#print axioms interval_transfer
#check @interval_wedge
#print axioms interval_wedge
#check @interval_wedge_graph
#print axioms interval_wedge_graph
#check @window_affiliation
#print axioms window_affiliation
#check @locally_affiliated
#print axioms locally_affiliated
#check @tensor_affiliation
#print axioms tensor_affiliation
