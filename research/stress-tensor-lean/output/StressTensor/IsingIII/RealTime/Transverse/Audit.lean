module
import StressTensor.IsingIII.RealTime.Transverse.Transfer
import StressTensor.IsingIII.RealTime.Transverse.Axis
import StressTensor.IsingIII.RealTime.Transverse.Branch
import StressTensor.IsingIII.RealTime.Transverse.Order
import StressTensor.IsingIII.RealTime.Transverse.Turn
import StressTensor.IsingIII.RealTime.Transverse.Horizontal
import StressTensor.IsingIII.RealTime.Transverse.Glue
import StressTensor.IsingIII.RealTime.Transverse.Line
import StressTensor.IsingIII.RealTime.Transverse.Existence
import StressTensor.IsingIII.RealTime.Transverse.Geometry
import StressTensor.IsingIII.RealTime.Transverse.Window
import StressTensor.IsingIII.RealTime.Transverse.Wedge

open StressTensor.IsingIII.RealTime.Transverse

#check @plane_zero
#print axioms plane_zero
#check @plane_symmetric
#print axioms plane_symmetric
#check @reverse_above
#print axioms reverse_above
#check @product_compress
#print axioms product_compress
#check @forward
#print axioms forward
#check @backward
#print axioms backward

#check @E
#print axioms E
#check @E_real
#print axioms E_real
#check @E_zero
#print axioms E_zero
#check @E_contract
#print axioms E_contract
#check @E_add
#print axioms E_add
#check @E_imag
#print axioms E_imag
#check @E_line'
#print axioms E_line'
#check @E_line
#print axioms E_line
#check @E_split
#print axioms E_split
#check @E_inner
#print axioms E_inner
#check @E_apply
#print axioms E_apply

#check @positive
#print axioms positive
#check @negative
#print axioms negative
#check @positive_hol
#print axioms positive_hol
#check @negative_hol
#print axioms negative_hol
#check @positive_real
#print axioms positive_real
#check @negative_real
#print axioms negative_real

#check @experiment
#print axioms experiment
#check @experiment_positive
#print axioms experiment_positive
#check @experiment_negative
#print axioms experiment_negative
#check @phase_positive
#print axioms phase_positive
#check @phase_negative
#print axioms phase_negative

#check @shell_left
#print axioms shell_left
#check @turn_stress
#print axioms turn_stress
#check @turn_reading
#print axioms turn_reading

#check @strip
#print axioms strip
#check @turn_experiment
#print axioms turn_experiment
#check @horizontal
#print axioms horizontal

#check @open_strip
#print axioms open_strip
#check @strip_unique
#print axioms strip_unique
#check @window_unique
#print axioms window_unique
#check @Glued
#print axioms Glued
#check @Glued.hol
#print axioms Glued.hol
#check @Glued.positive
#print axioms Glued.positive
#check @Glued.negative
#print axioms Glued.negative
#check @glue
#print axioms glue

#check @E_cut
#print axioms E_cut
#check @E_cut'
#print axioms E_cut'
#check @Glued.positive_le
#print axioms Glued.positive_le
#check @Glued.negative_le
#print axioms Glued.negative_le
#check @Glued.positive_line
#print axioms Glued.positive_line
#check @Glued.negative_line
#print axioms Glued.negative_line

#check @common_experiment
#print axioms common_experiment
#check @realization
#print axioms realization
#check @exists_glued
#print axioms exists_glued
#check @Glued.unique
#print axioms Glued.unique

#check @normal
#print axioms normal
#check @normal_height
#print axioms normal_height
#check @motion_time
#print axioms motion_time
#check @motion_height
#print axioms motion_height
#check @region_height
#print axioms region_height
#check @opposite_height
#print axioms opposite_height
#check @section_height
#print axioms section_height
#check @disk_margin
#print axioms disk_margin
#check @separation
#print axioms separation

#check @shiftTest
#print axioms shiftTest
#check @shiftTest_continuous
#print axioms shiftTest_continuous
#check @shiftTest_smooth
#print axioms shiftTest_smooth
#check @shiftTest_compact
#print axioms shiftTest_compact
#check @mem_shiftTest
#print axioms mem_shiftTest
#check @shift_margin
#print axioms shift_margin
#check @shiftTest_support
#print axioms shiftTest_support
#check @shift_apply
#print axioms shift_apply
#check @shift_operator
#print axioms shift_operator
#check @shift_average
#print axioms shift_average

#check @wedge_generator
#print axioms wedge_generator
