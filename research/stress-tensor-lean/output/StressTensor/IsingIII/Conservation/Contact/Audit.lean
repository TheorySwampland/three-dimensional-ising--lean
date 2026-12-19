module

import StressTensor.IsingIII.Conservation.Contact.Main
import StressTensor.IsingIII.Conservation.Contact.Weighted
import StressTensor.IsingIII.Conservation.Contact.Flat
import StressTensor.IsingIII.Conservation.Contact.Balance
import StressTensor.IsingIII.Conservation.Contact.Evaluation
import StressTensor.IsingIII.Conservation.Contact.Pattern
import StressTensor.IsingIII.Conservation.Contact.Word
import StressTensor.IsingIII.Conservation.Contact.Move
import StressTensor.IsingIII.Conservation.Contact.Pairing
import StressTensor.IsingIII.Conservation.Contact.Periodic
import StressTensor.IsingIII.Conservation.Contact.Push
import StressTensor.IsingIII.Conservation.Contact.Support
import StressTensor.IsingIII.Conservation.Contact.Patch
import StressTensor.IsingIII.Conservation.Contact.Slice
import StressTensor.IsingIII.Conservation.Contact.Torus
import StressTensor.IsingIII.Conservation.Contact.Definition

namespace StressTensor.IsingIII.Conservation.Lattice

#check @Loc
#print axioms Loc
#check @State
#print axioms State
#check @Reading
#print axioms Reading
#check @cube
#print axioms cube
#check @axis
#print axioms axis
#check @Reads
#print axioms Reads
#check @translate
#print axioms translate
#check @divergence
#print axioms divergence
#check @value
#print axioms value
#check @fill
#print axioms fill
#check @blockWeight
#print axioms blockWeight
#check @Contact
#print axioms Contact
#check @margin
#print axioms margin
#check @Flat
#print axioms Flat
#check @response
#print axioms response
#check @RelativeContact
#print axioms RelativeContact

#check @Point
#print axioms Point
#check @Path
#print axioms Path
#check @wrap
#print axioms wrap
#check @atPoint
#print axioms atPoint
#check @sample
#print axioms sample
#check @block
#print axioms block
#check @Observes
#print axioms Observes
#check @pathWeight
#print axioms pathWeight
#check @total
#print axioms total
#check @wrap_zero
#print axioms wrap_zero
#check @wrap_add
#print axioms wrap_add
#check @wrap_sub
#print axioms wrap_sub
#check @mem_cube
#print axioms mem_cube
#check @cube_mono
#print axioms cube_mono
#check @add_cube
#print axioms add_cube
#check @sub_cube
#print axioms sub_cube
#check @axis_mem
#print axioms axis_mem
#check @short_int_eq
#print axioms short_int_eq
#check @wrap_inj
#print axioms wrap_inj
#check @translate_sample
#print axioms translate_sample

#check @patch
#print axioms patch
#check @Slice
#print axioms Slice
#check @Slice.push
#print axioms Slice.push

#check @near_iff_offset
#print axioms near_iff_offset
#check @near_mono
#print axioms near_mono
#check @near_trans
#print axioms near_trans
#check @patch_self
#print axioms patch_self
#check @patch_symm
#print axioms patch_symm
#check @patch_mono
#print axioms patch_mono
#check @patch_trans
#print axioms patch_trans
#check @patch_disjoint
#print axioms patch_disjoint
#check @patch_step
#print axioms patch_step
#check @patch_box
#print axioms patch_box
#check @block_iff
#print axioms block_iff
#check @block_mono
#print axioms block_mono
#check @block_symm
#print axioms block_symm
#check @block_trans
#print axioms block_trans

#check @Confined
#print axioms Confined
#check @Confined.mono
#print axioms Confined.mono
#check @Confined.outside
#print axioms Confined.outside
#check @Confined.sum
#print axioms Confined.sum
#check @Confined.smul
#print axioms Confined.smul
#check @Confined.mul
#print axioms Confined.mul
#check @Confined.supported
#print axioms Confined.supported
#check @confined_one
#print axioms confined_one
#check @confined_diag
#print axioms confined_diag
#check @Confined.comm_diag
#print axioms Confined.comm_diag

#check @Slice.push_mul
#print axioms Slice.push_mul
#check @Slice.push_one
#print axioms Slice.push_one
#check @Slice.push_sum
#print axioms Slice.push_sum
#check @Slice.push_smul
#print axioms Slice.push_smul
#check @Slice.push_U
#print axioms Slice.push_U
#check @Slice.push_entry
#print axioms Slice.push_entry
#check @Slice.push_confined
#print axioms Slice.push_confined
#check @local_sum_of_patch
#print axioms local_sum_of_patch
#check @Slice.plane_scalar
#print axioms Slice.plane_scalar

#check @FlatOn
#print axioms FlatOn
#check @periodicResponse
#print axioms periodicResponse
#check @PeriodicTest
#print axioms PeriodicTest
#check @reads_divergence
#print axioms reads_divergence

#check @Layer
#print axioms Layer
#check @Test
#print axioms Test
#check @factors
#print axioms factors
#check @layerDiag
#print axioms layerDiag
#check @Slice.factor
#print axioms Slice.factor
#check @Slice.pair
#print axioms Slice.pair
#check @Uses
#print axioms Uses
#check @Distant
#print axioms Distant
#check @Avoids
#print axioms Avoids
#check @layerDiag_one
#print axioms layerDiag_one
#check @Slice.factor_apply
#print axioms Slice.factor_apply
#check @Slice.pair_one
#print axioms Slice.pair_one
#check @Slice.pair_zero
#print axioms Slice.pair_zero
#check @Slice.pair_sum
#print axioms Slice.pair_sum
#check @Slice.pair_smul
#print axioms Slice.pair_smul
#check @Slice.pair_sub
#print axioms Slice.pair_sub
#check @Slice.pair_add
#print axioms Slice.pair_add
#check @total_sum
#print axioms total_sum
#check @total_scale
#print axioms total_scale

#check @next_ne
#print axioms next_ne
#check @attach
#print axioms attach
#check @attach_other
#print axioms attach_other
#check @attach_one
#print axioms attach_one
#check @factors_attach
#print axioms factors_attach
#check @Slice.peel
#print axioms Slice.peel
#check @Slice.pair_move
#print axioms Slice.pair_move

#check @portion
#print axioms portion
#check @Slice.word
#print axioms Slice.word
#check @LayerLocal
#print axioms LayerLocal
#check @LayerLocal.diag
#print axioms LayerLocal.diag
#check @Slice.word_confined
#print axioms Slice.word_confined
#check @Distant.comm
#print axioms Distant.comm
#check @Avoids.head
#print axioms Avoids.head
#check @Avoids.tail
#print axioms Avoids.tail
#check @portion_succ
#print axioms portion_succ
#check @Slice.word_pair
#print axioms Slice.word_pair

#check @length
#print axioms length
#check @reach
#print axioms reach
#check @center
#print axioms center
#check @clock
#print axioms clock
#check @clock_lt
#print axioms clock_lt
#check @clock_cast
#print axioms clock_cast
#check @offset_mem
#print axioms offset_mem
#check @Pattern
#print axioms Pattern
#check @restrictTo
#print axioms restrictTo
#check @realize
#print axioms realize
#check @sectionTest
#print axioms sectionTest
#check @sectionTest_local
#print axioms sectionTest_local
#check @portion_section
#print axioms portion_section
#check @Reads.expansion
#print axioms Reads.expansion
#check @Slice.insert
#print axioms Slice.insert
#check @Slice.insert_confined
#print axioms Slice.insert_confined
#check @Slice.pair_insert
#print axioms Slice.pair_insert

#check @evaluate
#print axioms evaluate
#check @eval_sum
#print axioms eval_sum
#check @eval_scale
#print axioms eval_scale
#check @eval_sub
#print axioms eval_sub
#check @Slice.atReading
#print axioms Slice.atReading
#check @Slice.eval_at
#print axioms Slice.eval_at
#check @center_time
#print axioms center_time
#check @center_first
#print axioms center_first
#check @center_second
#print axioms center_second
#check @eval_divergence
#print axioms eval_divergence
#check @observes_exterior
#print axioms observes_exterior
#check @avoids_one
#print axioms avoids_one

#check @Slice.balance
#print axioms Slice.balance
#check @Slice.balance_zero
#print axioms Slice.balance_zero
#check @Slice.sum_fixed
#print axioms Slice.sum_fixed
#check @Slice.sum_scalar
#print axioms Slice.sum_scalar

#check @FlatOn.away
#print axioms FlatOn.away
#check @layer_near
#print axioms layer_near
#check @Uses.avoids
#print axioms Uses.avoids
#check @FlatOn.on_patch
#print axioms FlatOn.on_patch
#check @weighted_entry
#print axioms weighted_entry
#check @Slice.charge
#print axioms Slice.charge
#check @Slice.charge_comm
#print axioms Slice.charge_comm

#check @sum_by_parts
#print axioms sum_by_parts
#check @replace_difference
#print axioms replace_difference
#check @differences
#print axioms differences
#check @replace_divergence
#print axioms replace_divergence
#check @Slice.eval_weighted
#print axioms Slice.eval_weighted
#check @Slice.matrix_difference
#print axioms Slice.matrix_difference
#check @Slice.plane_cancel
#print axioms Slice.plane_cancel
#check @Slice.product_test
#print axioms Slice.product_test

#check @reduce_to_products
#print axioms reduce_to_products
#check @periodic_test
#print axioms periodic_test
#check @relative_at
#print axioms relative_at
#check @relative_contact
#print axioms relative_contact
#check @relative
#print axioms relative
