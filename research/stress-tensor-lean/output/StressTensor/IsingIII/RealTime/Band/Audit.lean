module

import StressTensor.IsingIII.RealTime.Band.Core

open StressTensor.IsingIII.RealTime.Band

#check @low
#print axioms low
#check @low_zero
#print axioms low_zero
#check @low_mono
#print axioms low_mono
#check @space
#print axioms space
#check @proj
#print axioms proj
#check @proj_mem
#print axioms proj_mem
#check @proj_eq_self
#print axioms proj_eq_self
#check @norm_proj
#print axioms norm_proj
#check @proj_inner
#print axioms proj_inner
#check @ortho
#print axioms ortho
#check @packet_eq_low
#print axioms packet_eq_low
#check @packet_one_low
#print axioms packet_one_low
#check @packet_zero_high
#print axioms packet_zero_high
#check @exists_cut
#print axioms exists_cut
#check @norm_packet
#print axioms norm_packet
#check @continuation_packet
#print axioms continuation_packet
#check @lift
#print axioms lift
#check @heat_lift
#print axioms heat_lift
#check @norm_lift_exp
#print axioms norm_lift_exp
#check @norm_lift_proj
#print axioms norm_lift_proj
#check @norm_lift
#print axioms norm_lift
#check @lift_proj
#print axioms lift_proj
#check @proj_of_ne
#print axioms proj_of_ne
#check @proj_proj
#print axioms proj_proj
#check @proj_diff
#print axioms proj_diff
#check @sum_proj
#print axioms sum_proj
#check @total_low
#print axioms total_low
#check @tendsto_proj
#print axioms tendsto_proj
#check @orthogonal
#print axioms orthogonal
#check @norm_sum
#print axioms norm_sum
#check @summable_iff
#print axioms summable_iff
#check @hasSum_norm_sq
#print axioms hasSum_norm_sq
#check @parseval
#print axioms parseval
#check @hasSum_proj
#print axioms hasSum_proj
#check @eq_of_proj
#print axioms eq_of_proj
#check @adjoint_time
#print axioms adjoint_time
#check @commute_packet
#print axioms commute_packet
#check @packet_time
#print axioms packet_time
#check @map_low
#print axioms map_low
#check @map_space
#print axioms map_space
#check @proj_commute
#print axioms proj_commute
#check @proj_time
#print axioms proj_time
#check @proj_heat
#print axioms proj_heat
#check @lift_time
#print axioms lift_time
#check @lift_mem
#print axioms lift_mem
#check @lift_heat
#print axioms lift_heat
#check @heat_injective
#print axioms heat_injective
#check @smooth
#print axioms smooth
#check @energy_mem
#print axioms energy_mem
#check @rotation_norm
#print axioms rotation_norm
#check @wave_mem
#print axioms wave_mem
#check @center_mem
#print axioms center_mem
#check @wave_smooth
#print axioms wave_smooth
#check @wave_deriv
#print axioms wave_deriv
#check @scalar_chord
#print axioms scalar_chord
#check @wave_sub
#print axioms wave_sub
#check @center_norm
#print axioms center_norm
#check @center_bound
#print axioms center_bound
#check @wave_iterated
#print axioms wave_iterated
#check @center_iterate
#print axioms center_iterate
#check @V
#print axioms V
#check @smooth_V
#print axioms smooth_V
#check @iteratedDeriv_V_mem
#print axioms iteratedDeriv_V_mem
#check @norm_iteratedDeriv_V
#print axioms norm_iteratedDeriv_V
#check @shift
#print axioms shift
#check @weight
#print axioms weight
#check @energy_smooth
#print axioms energy_smooth
#check @shift_smooth
#print axioms shift_smooth
#check @power_smooth
#print axioms power_smooth
#check @shift_mem
#print axioms shift_mem
#check @power_mem
#print axioms power_mem
#check @proj_energy
#print axioms proj_energy
#check @proj_shift
#print axioms proj_shift
#check @proj_power
#print axioms proj_power
#check @energy_upper
#print axioms energy_upper
#check @shift_lower
#print axioms shift_lower
#check @shift_upper
#print axioms shift_upper
#check @power_lower
#print axioms power_lower
#check @power_upper
#print axioms power_upper
#check @weight_lower
#print axioms weight_lower
#check @weight_upper
#print axioms weight_upper
#check @weight_summable
#print axioms weight_summable
#check @weight_le
#print axioms weight_le
#check @shift_le
#print axioms shift_le
#check @energy_sum
#print axioms energy_sum
#check @energy_summable
#print axioms energy_summable
#check @generator_of_weight
#print axioms generator_of_weight
#check @weight_mono
#print axioms weight_mono
#check @energy_weight
#print axioms energy_weight
#check @contDiff_of_weight
#print axioms contDiff_of_weight
#check @smooth_iff
#print axioms smooth_iff
#check @cost
#print axioms cost
#check @cost_summable
#print axioms cost_summable
#check @cost_pos
#print axioms cost_pos
#check @weighted_proj_le
#print axioms weighted_proj_le
#check @absolute_point
#print axioms absolute_point
#check @absolute_summable
#print axioms absolute_summable
#check @absolute_le
#print axioms absolute_le
#check @norm_summable
#print axioms norm_summable
#check @power_norm_summable
#print axioms power_norm_summable
#check @phase_norm
#print axioms phase_norm
#check @norm_continuation
#print axioms norm_continuation
#check @norm_heat_proj
#print axioms norm_heat_proj
#check @norm_proj_heat
#print axioms norm_proj_heat
#check @proj_fixed_zero
#print axioms proj_fixed_zero
#check @proj_fixed
#print axioms proj_fixed
#check @fixed_mem
#print axioms fixed_mem
#check @heat_power
#print axioms heat_power
#check @heat_power_tendsto
#print axioms heat_power_tendsto
#check @heat_power_apply
#print axioms heat_power_apply
#check @power_sum
#print axioms power_sum
#check @finite_heat
#print axioms finite_heat
#check @finite_smooth
#print axioms finite_smooth
#check @finite_power_tendsto
#print axioms finite_power_tendsto
#check @range_power_tendsto
#print axioms range_power_tendsto
#check @GraphCore
#print axioms GraphCore
#check @GraphCore.mono
#print axioms GraphCore.mono
#check @power_sub
#print axioms power_sub
#check @shift_heat_bound
#print axioms shift_heat_bound
#check @heat_step_bound
#print axioms heat_step_bound
#check @heat_power_bound
#print axioms heat_power_bound
#check @heat_power_continuous
#print axioms heat_power_continuous
#check @heat_core
#print axioms heat_core
#check @core_of_dense
#print axioms core_of_dense
#check @transport_smooth
#print axioms transport_smooth
#check @transport_energy
#print axioms transport_energy
#check @transport_power
#print axioms transport_power
#check @GraphCore.pullback
#print axioms GraphCore.pullback
