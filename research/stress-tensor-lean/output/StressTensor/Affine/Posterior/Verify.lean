module

import StressTensor.Affine.Posterior.Main
import StressTensor.Affine.Posterior.Order
import StressTensor.Affine.Posterior.Weighted
import StressTensor.Affine.Posterior.Tilt
import StressTensor.Affine.Posterior.Coefficient
import StressTensor.Affine.Posterior.Spread
import StressTensor.Affine.Posterior.Separation
import StressTensor.Affine.Posterior.Regime

namespace StressTensor.Affine.Posterior

#print axioms finite_moments
#print axioms tendsto_conditional
#print axioms transfer
#print axioms moments
#print axioms small_dose
#print axioms mask_moments
#print axioms mask_order
#print axioms reweight
#print axioms Tilt.window
#print axioms dual_square_sharp
#print axioms coefficient_of_tilt
#print axioms spread_dose
#print axioms derivative_square
#print axioms small_regime

end StressTensor.Affine.Posterior
