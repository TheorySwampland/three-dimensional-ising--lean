module

import StressTensor.IsingIII.Tilt.Main
import StressTensor.IsingIII.Tilt.Change.Main

/-! Types and dependencies for the boost laws, their tube extensions,
and the continuation from one strictly ordered configuration. -/

set_option pp.proofs true

#check @StressTensor.IsingIII.Tilt.proj
#print axioms StressTensor.IsingIII.Tilt.proj
#check @StressTensor.IsingIII.Tilt.clock
#print axioms StressTensor.IsingIII.Tilt.clock
#check @StressTensor.IsingIII.Tilt.L
#print axioms StressTensor.IsingIII.Tilt.L
#check @StressTensor.IsingIII.Tilt.Transforms
#print axioms StressTensor.IsingIII.Tilt.Transforms
#check @StressTensor.IsingIII.Tilt.FiniteAction
#print axioms StressTensor.IsingIII.Tilt.FiniteAction
#check @StressTensor.IsingIII.Tilt.Covariant
#print axioms StressTensor.IsingIII.Tilt.Covariant
#check @StressTensor.IsingIII.Tilt.Marked
#print axioms StressTensor.IsingIII.Tilt.Marked
#check @StressTensor.IsingIII.Tilt.Marked.covariant
#print axioms StressTensor.IsingIII.Tilt.Marked.covariant
#check @StressTensor.IsingIII.Tilt.tube_covariant
#print axioms StressTensor.IsingIII.Tilt.tube_covariant
#check @StressTensor.IsingIII.Tilt.Channel
#print axioms StressTensor.IsingIII.Tilt.Channel
#check @StressTensor.IsingIII.Tilt.evaluate
#print axioms StressTensor.IsingIII.Tilt.evaluate
#check @StressTensor.IsingIII.Tilt.Action
#print axioms StressTensor.IsingIII.Tilt.Action
#check @StressTensor.IsingIII.Tilt.exists_action
#print axioms StressTensor.IsingIII.Tilt.exists_action
#check @StressTensor.IsingIII.Tilt.Action.cons
#print axioms StressTensor.IsingIII.Tilt.Action.cons
#check @StressTensor.IsingIII.Tilt.analytic_radius
#print axioms StressTensor.IsingIII.Tilt.analytic_radius
#check @StressTensor.IsingIII.Tilt.move
#print axioms StressTensor.IsingIII.Tilt.move
#check @StressTensor.IsingIII.Tilt.move_continuous
#print axioms StressTensor.IsingIII.Tilt.move_continuous
#check @StressTensor.IsingIII.Tilt.move_diff
#print axioms StressTensor.IsingIII.Tilt.move_diff
#check @StressTensor.IsingIII.Tilt.move_spatial
#print axioms StressTensor.IsingIII.Tilt.move_spatial
#check @StressTensor.IsingIII.Tilt.move_zero
#print axioms StressTensor.IsingIII.Tilt.move_zero
#check @StressTensor.IsingIII.Tilt.shifted
#print axioms StressTensor.IsingIII.Tilt.shifted
#check @StressTensor.IsingIII.Tilt.Action.real
#print axioms StressTensor.IsingIII.Tilt.Action.real
#check @StressTensor.IsingIII.Tilt.shifted_spatial
#print axioms StressTensor.IsingIII.Tilt.shifted_spatial
#check @StressTensor.IsingIII.Tilt.shifted_analytic
#print axioms StressTensor.IsingIII.Tilt.shifted_analytic
#check @StressTensor.IsingIII.Tilt.vertical
#print axioms StressTensor.IsingIII.Tilt.vertical
#check @StressTensor.IsingIII.Tilt.inward
#print axioms StressTensor.IsingIII.Tilt.inward
#check @StressTensor.IsingIII.Tilt.arc_seed
#print axioms StressTensor.IsingIII.Tilt.arc_seed
#check @StressTensor.IsingIII.Tilt.branch_of_inward
#print axioms StressTensor.IsingIII.Tilt.branch_of_inward
#check @StressTensor.IsingIII.Tilt.matrix_eq
#print axioms StressTensor.IsingIII.Tilt.matrix_eq
#check @StressTensor.IsingIII.Tilt.marked_iff
#print axioms StressTensor.IsingIII.Tilt.marked_iff
#check @StressTensor.IsingIII.Tilt.covariant_of_extension
#print axioms StressTensor.IsingIII.Tilt.covariant_of_extension
#check @StressTensor.IsingIII.Tilt.marked_of_stress
#print axioms StressTensor.IsingIII.Tilt.marked_of_stress
#check @StressTensor.IsingIII.Tilt.Action.strict
#print axioms StressTensor.IsingIII.Tilt.Action.strict
#check @StressTensor.IsingIII.Tilt.Action.separated
#print axioms StressTensor.IsingIII.Tilt.Action.separated
