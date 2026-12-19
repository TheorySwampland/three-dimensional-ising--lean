module

import StressTensor.IsingIII.RealTime.Unit.Main
import StressTensor.IsingIII.RealTime.Unit.Plane
import StressTensor.IsingIII.RealTime.Unit.Local
import StressTensor.IsingIII.RealTime.Unit.Wedge
import StressTensor.IsingIII.RealTime.Unit.Generation
import StressTensor.IsingIII.RealTime.Unit.Identification

open StressTensor.IsingIII.RealTime.Unit

#check @exists_model
#print axioms exists_model
#check @model
#print axioms model
#check @Model.reconstruction
#print axioms Model.reconstruction
#check @Model.distribution
#print axioms Model.distribution
#check @Model.nonzero
#print axioms Model.nonzero
#check @Model.gram
#print axioms Model.gram
#check @Model.J
#print axioms Model.J
#check @Model.word
#print axioms Model.word
#check @Model.word_symm
#print axioms Model.word_symm
#check @Model.vacuum
#print axioms Model.vacuum
#check @Model.translation
#print axioms Model.translation
#check @Model.time
#print axioms Model.time
#check @Model.axis
#print axioms Model.axis
#check @Model.heat
#print axioms Model.heat

#check @Model.identification
#print axioms Model.identification
#check @Model.identification_apply
#print axioms Model.identification_apply
#check @Model.identification_vacuum
#print axioms Model.identification_vacuum
#check @Model.receiveIso
#print axioms Model.receiveIso
#check @Model.receiveIso_apply
#print axioms Model.receiveIso_apply
#check @Model.receiving
#print axioms Model.receiving
#check @Model.receiving_norm
#print axioms Model.receiving_norm
#check @Model.project
#print axioms Model.project
#check @Model.transfer
#print axioms Model.transfer

#check @Model.graph_iff
#print axioms Model.graph_iff
#check @Model.guard
#print axioms Model.guard
#check @Model.guard_symm
#print axioms Model.guard_symm
#check @Model.localAlg_iff
#print axioms Model.localAlg_iff
#check @Model.commutant_iff
#print axioms Model.commutant_iff

#check @Model.pull_localAlg
#print axioms Model.pull_localAlg
#check @Model.push_localAlg
#print axioms Model.push_localAlg
#check @Model.generate
#print axioms Model.generate
#check @Model.strong_locality
#print axioms Model.strong_locality
#check @Model.wedge_duality
#print axioms Model.wedge_duality
#check @wedge_duality
#print axioms wedge_duality
#check @moved_wedge_duality
#print axioms moved_wedge_duality

#check @Model.planeOp
#print axioms Model.planeOp
#check @Model.planeOp_eq
#print axioms Model.planeOp_eq
#check @Model.pull_clock
#print axioms Model.pull_clock
#check @Model.pull_planeOp
#print axioms Model.pull_planeOp
#check @Model.cylinder
#print axioms Model.cylinder
#check @Model.generator
#print axioms Model.generator
#check @Model.generated
#print axioms Model.generated
#check @Model.generator_selfAdjoint
#print axioms Model.generator_selfAdjoint
#check @Model.generated_le
#print axioms Model.generated_le
#check @Model.localAlg_le_generated
#print axioms Model.localAlg_le_generated
#check @Model.preserve_graph
#print axioms Model.preserve_graph

#check @Model.generated_le_completion
#print axioms Model.generated_le_completion
#check @Model.generated_eq_of_dual
#print axioms Model.generated_eq_of_dual
#check @Model.generated_right
#print axioms Model.generated_right
#check @Model.generated_left
#print axioms Model.generated_left
