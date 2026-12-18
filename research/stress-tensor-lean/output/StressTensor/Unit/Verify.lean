import StressTensor.Unit.Coarse
import StressTensor.Unit.Remote
import StressTensor.Unit.Crop

/-! Dependency audit for the calibration and the two-scale comparison. -/

open StressTensor.Unit

#print axioms fixed_of_increment
#print axioms signed_of_increment
#print axioms Comparison.signed_of_probe
#print axioms MovingScaleLimit.fixed_ne
#print axioms SmearedScaleLimit.fixed_ne
#print axioms calibrated_of_strong
#print axioms calibrated_signed
#print axioms CalibratedSigned.projected_error
#print axioms CalibratedSigned.shrinking_of_witness
#print axioms Channel.slow_of_pair
#print axioms Channel.native_pair
#print axioms Channel.fixed_lower
#print axioms stress_of_representatives
#print axioms strong_traceless
#print axioms native_strong
#print axioms tail_of_crop
#print axioms coefficient_tail
#print axioms coefficient_reference
#print axioms side_estimate
#print axioms channel_estimate
