module

import StressTensor.IsingIII.WardCharge.Surface.Main
import StressTensor.IsingIII.WardCharge.Surface.Polar
import StressTensor.IsingIII.WardCharge.Surface.Profile
import StressTensor.IsingIII.WardCharge.Surface.Layer
import StressTensor.IsingIII.WardCharge.Surface.Continuity
import StressTensor.IsingIII.WardCharge.Surface.Gauss
import StressTensor.IsingIII.WardCharge.Surface.Localize
import StressTensor.IsingIII.WardCharge.Surface.Ball.Main
import StressTensor.IsingIII.WardCharge.Surface.Ball.Gauss

/-! Verify the surface charge, the geometric divergence theorem on
physical balls and the normalization of the two boundary readings. -/

open StressTensor.IsingIII.WardCharge.Surface

#check @area_univ
#print axioms area_univ

#check @polar_integrable
#print axioms polar_integrable

#check @polar_integral
#print axioms polar_integral

#check @tendsto_edge
#print axioms tendsto_edge

#check @sphere_regular
#print axioms sphere_regular

#check @layer_reading
#print axioms layer_reading

#check @current_conserved
#print axioms current_conserved

#check @localized_div
#print axioms localized_div

#check @region_flux
#print axioms region_flux

#check @Ball.gauss
#print axioms Ball.gauss

#check @Ball.boundary_mass
#print axioms Ball.boundary_mass

#check @Ball.boundary_support
#print axioms Ball.boundary_support

#check @Ball.isGaussRegion
#print axioms Ball.isGaussRegion

#check @Ball.indicator_eq
#print axioms Ball.indicator_eq

#check @Ball.flux_eq
#print axioms Ball.flux_eq

#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.sphere_conformal_charge
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.sphere_conformal_charge

#check @QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region.region_conformal_charge
#print axioms QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region.region_conformal_charge
